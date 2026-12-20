/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalNative

/-! # Full private headline statement: measured ideal and a *single* measured upper model
The finite tape is identified on every measurable rectangle with this precise model's actual
stationary entering-flux observations, with no masking restriction. It is not a free certificate. -/
@[expose] public section
noncomputable section
namespace C195Palomar.Obs
open MeasureTheory Set
open scoped ENNReal NNReal
open Classical

def cross (M : Model) (x y : M.X) : ℝ := let _ := M.finite; if M.label x≠M.label y then M.rates.rate x y else 0
def crossingFlux (M : Model) (b : Bool) : ℝ :=
  let _ := M.finite
  ∑ x, if M.label x=b then M.rates.π x*(∑ y,cross M x y) else 0

def pinned (M : Model) (a : ℝ) (x : M.X) : let _ := M.ms; Measure (Path M.X) :=
  let _ := M.ms
  let _ := M.finite
  (ENNReal.ofReal (M.rates.π x))⁻¹ • M.path.restrict {f | f.1 a=x}
def chronological (M : Model) (b : Bool) (a : ℝ) (E : List (Set ℝ)) : ℝ≥0∞ :=
  let _ := M.ms
  let _ := M.finite
  ∑ x, if M.label x=b then
    ENNReal.ofReal (2*∑ z, M.rates.π z*cross M z x) *
      pinned M a x {f | (fun t=>M.label (f.1 t))∈complete a b E} else 0

def gateDepth (k : ℕ) := flankDim k + 2*(k+1) - 1
theorem gateLength (k : ℕ) : gateDepth k+1=flankDim k+2*(k+1) := by unfold gateDepth flankDim; omega
def packet (k : ℕ) (v : Fin (gateDepth k+1)→ℝ) (i : Fin (flankDim k+2*(k+1))) := v (Fin.cast (gateLength k).symm i)
def tapeGate (k : ℕ) (D : Set ℝ) := packet k ⁻¹' binGate k D
def rateOneLaw : Measure ℝ := (volume.restrict (Ioi (0:ℝ))).withDensity (fun t=>ENNReal.ofReal (1*Real.exp (-1*t)))
def tapeCorrelated (k : ℕ) (c : ℝ) (D : Measure (Fin (gateDepth k+1)→ℝ)) : Prop :=
  ¬∃ p : ℝ,0≤p ∧ D.real (tapeGate k (Ioc c (Ideal.hi c)))=p*rateOneLaw.real (Ioc c (Ideal.hi c)) ∧
    D.real (tapeGate k (Ioc (Ideal.hi c) (Ideal.hi c+Real.log 2)))=p*rateOneLaw.real (Ioc (Ideal.hi c) (Ideal.hi c+Real.log 2))

structure AdditionalChecks (M : Model) (k : ℕ) (c W ε : ℝ) : Prop where
  flux : ∀ b,crossingFlux M b=(1/2:ℝ)
  chronologicalPalm : ∀ (E : List (Option (Set ℝ))) (b : Bool) (a : ℝ),0≤a →
    ((inspected b E).length≤2*(k+1) ∨ ∃ q,∀ r∈inspected b E,r=q) →
    (∀ e,some e∈E→MeasurableSet e) →
    chronological M b a (E.map (fun e=>e.getD univ))=(E.map (fun e=>e.elim 1 expBand)).prod
  correlated : ∃ D : Measure (Fin (gateDepth k+1)→ℝ), IsProbabilityMeasure D ∧
    (∀ (E : Fin (gateDepth k+1)→Set ℝ), (∀ i, MeasurableSet (E i)) →
     ∀ a : ℝ, 0≤a → D (Set.univ.pi E) = chronological M false a (List.ofFn E)) ∧ tapeCorrelated k c D
  allShortMovies : ∀ t : ℝ,0≤t → t≤Ideal.lo c → t≤W →
    eventTV (telegraph.map (restrictFilm t)) (M.movie t)≤ENNReal.ofReal ε

/-- Every displayed conclusion is about the specified ideal and one common epsilon-dependent
stationary finite model. All finite competitors, not just the constructed models, enter the infima. -/
def FullClaim : Prop :=
  ∀ (k : ℕ) (c : ℝ), Real.log (3/2)≤c → ∀ (u v z τ : ℝ),0<u→u<v→
  v≤Ideal.threshold (2^(k+1)) 1→0<z→0<τ→τ<Ideal.lo c→z≤τ→
  (∃ Q : Measure Film, IsProbabilityMeasure Q ∧ IdealChecks k c τ Q) ∧
  ∃ S J P δ : ℝ,0<S ∧ 0<J ∧ 0<P ∧ 0<δ ∧
   (0<sigmaLower k u v z c ∧ 0<jumpLower k u v z c ∧ 0<peakLower k u v z c) ∧
    ∀ ε : ℝ,0<ε → ε≤δ →
    let W:=width k u v z c
    let I:=Ideal.target k c W
    SixRates I ε (sigmaLower k u v z c) (jumpLower k u v z c) (peakLower k u v z c) S J P ∧
    ∃ M : Model, SameWitness I ε S J P M ∧ MeasuredChecks M k τ ε ∧ AdditionalChecks M k c W ε

end C195Palomar.Obs
