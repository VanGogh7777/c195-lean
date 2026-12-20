/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Basic

/-! # Canonical finite stationary competitors and their three costs

This is a private component of a prospective full Palomar Challenge, not a substitute for
Theorem 1. No ideal law, upper witness, observation theorem or resource bound is assumed here.
The state description permits zero stationary weights and infinite entropy production. -/

@[expose] public section
noncomputable section
namespace C195Palomar
open MeasureTheory Set NormedSpace
open scoped ENNReal NNReal Matrix.Norms.Operator

/-- Raw jump rates, including the stationarity condition on a possibly reducible state space. -/
structure Rates (X : Type*) [Fintype X] where
  π : X → ℝ
  rate : X → X → ℝ
  weight_nonneg : ∀ x, 0 ≤ π x
  total : ∑ x, π x = 1
  nonneg : ∀ x y, 0 ≤ rate x y
  diagonal : ∀ x, rate x x = 0
  stationary : ∀ i, ∑ j, π i * rate i j = ∑ j, π j * rate j i

variable {X : Type*} [Fintype X]

/-- The generator retains the raw off-diagonal entries and subtracts the total exit rate. -/
def generator [DecidableEq X] (C : Rates X) : Matrix X X ℝ :=
  fun i j => C.rate i j - (if i = j then ∑ y, C.rate i y else 0)

open Classical in
/-- Time-ordered transitions come from the matrix exponential, not an unspecified path law. -/
def step [DecidableEq X] (C : Rates X) (p : Option (ℝ × X)) (t : ℝ) (j : X) : ℝ≥0∞ :=
  match p with
  | none => ENNReal.ofReal (C.π j)
  | some (a, i) => ENNReal.ofReal ((exp ((t - a) • generator C)) i j)

open Classical in
/-- Cylinder weight for a finite sequence of frame masks. -/
def frames [DecidableEq X] (C : Rates X) (F : ℝ → Set X) (p : Option (ℝ × X)) :
    List ℝ → ℝ≥0∞
  | [] => 1
  | t :: l => ∑ x, step C p t x * (if x ∈ F t then frames C F (some (t, x)) l else 0)

/-- At every time a regular hidden path has a constant right germ and a constant left germ. -/
def regular {S : Type*} (f : ℝ → S) : Prop := ∀ t : ℝ,
  (∃ b : ℝ, t < b ∧ ∀ s, t ≤ s → s < b → f s = f t) ∧
  (∃ a : ℝ, a < t ∧ ∃ y, ∀ s, a < s → s < t → f s = y)

/-- Hidden paths are not arbitrary pointwise versions of time-indexed processes. -/
abbrev Path (S : Type*) := {f : ℝ → S // regular f}

/-- The whole hidden path law agrees with the stationary finite-state CTMC on cylinders. -/
def hiddenLaw [DecidableEq X] [MeasurableSpace X] (C : Rates X) (P : Measure (ℝ → X)) : Prop :=
  ∀ l : List ℝ, l.Pairwise (· < ·) → ∀ F : ℝ → Set X,
    P {f | ∀ t ∈ l, f t ∈ F t} = frames C F none l

/-- All finite stationary competitors, without a dimension, rate, activity, or reversibility cap. -/
structure Model where
  X : Type
  finite : Fintype X
  dec : DecidableEq X
  ms : MeasurableSpace X
  single : @MeasurableSingletonClass X ms
  rates : @Rates X finite
  path : let _ := ms; Measure (Path X)
  prob : let _ := ms; IsProbabilityMeasure path
  law : let _ := ms; let _ := finite; let _ := dec
    hiddenLaw rates (path.map Subtype.val)
  label : X → Bool

/-- Observe the fixed Boolean label on a translated finite time window. -/
def readWindow {S : Type*} (d : S → Bool) (a W : ℝ) (f : ℝ → S) (t : Icc 0 W) : Bool :=
  d (f (t + a))

/-- The measured finite movie, not only an array of regularly sampled frames. -/
def Model.movie (M : Model) (W : ℝ) : Measure (Icc 0 W → Bool) :=
  let _ := M.ms
  M.path.map (readWindow M.label 0 W ∘ Subtype.val)

/-- Supremum of event-mass discrepancies across the entire finite-window sigma algebra. -/
def eventTV {Y : Type*} [MeasurableSpace Y] (P Q : Measure Y) : ℝ≥0∞ :=
  ⨆ E : {s : Set Y // MeasurableSet s}, max (P E.val - Q E.val) (Q E.val - P E.val)

open Classical in
/-- Entropy production is infinite if stationary positive support has an unpaired forward edge. -/
def Model.diss (M : Model) : ℝ≥0∞ :=
  let _ := M.finite
  let C := M.rates
  if ∀ i j : {i : M.X // 0 < C.π i}, 0 < C.rate i j → 0 < C.rate j i then
    ENNReal.ofReal (∑ i, ∑ j, (C.π i * C.rate i j) *
      Real.log ((C.π i * C.rate i j) / (C.π j * C.rate j i)))
  else ⊤

/-- Actual stationary hidden-state jump intensity, not a uniformization rate. -/
def Model.jumps (M : Model) : ℝ≥0∞ :=
  let _ := M.finite
  ENNReal.ofReal (∑ i, ∑ j, M.rates.π i * M.rates.rate i j)

/-- Worst total exit rate on positive stationary support only. -/
def Model.peak (M : Model) : ℝ≥0∞ :=
  let _ := M.finite
  ⨆ x : {i : M.X // 0 < M.rates.π i}, ENNReal.ofReal (∑ j, M.rates.rate x j)

/-- True infimum in extended nonnegative reals; an empty feasible class has value infinity. -/
def optCost {W : ℝ} (I : Measure (Icc 0 W → Bool)) (ε : ℝ) (c : Model → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ M : {M : Model // eventTV I (M.movie W) ≤ ENNReal.ofReal ε}, c M.val

end C195Palomar
end
end

/-! # Explicit ideal binary movie for C195
The finite-word index, parity stencil, two duration rows, mixture of product measures,
and stationary length-biased suspension are fixed, never chosen by the solution. -/
@[expose] public section
noncomputable section
namespace C195Palomar.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
open Classical
abbrev Word (k : ℕ) := Fin (k+1) → ZMod 2
abbrev Env (k : ℕ) := ℤ → Word k
abbrev Ix := Bool × ℤ
abbrev Holds := Ix → ℝ≥0
abbrev Lengths := ℤ → ℝ≥0
abbrev Origin := Lengths × ℝ

def alphabet (k : ℕ) : Bool → Type | false => Word k | true => ZMod 2

def threshold (N i : ℕ) := -Real.log (1-(i:ℝ)/N)
def above (s t : ℝ) : ℝ := if s<t then 1 else 0
def survive (N i : ℕ) (t : ℝ) : ℝ := if i=0 then 1 else if N ≤ i then 0 else above (threshold N i) t
def wordIndex (k : ℕ) : Word k ≃ Fin (2^(k+1)) :=
  ((Fin.revPerm (n:=k+1)).arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv
def wordRow (k : ℕ) (t : ℝ) (x : Word k) : ℝ :=
  let i := wordIndex k x
  survive (2^(k+1)) i t - survive (2^(k+1)) (i+1) t
def lo (c : ℝ) := c - Real.log (3/2)
def hi (c : ℝ) := c + Real.log 2
def pulse (c t : ℝ) := above (lo c) t - 2*above c t + above (hi c) t
def parityRow (c t : ℝ) (j : ZMod 2) : ℝ := (1+(if j=0 then 1 else (-1))*pulse c t)/2

def row (k : ℕ) (c : ℝ) (b : Bool) : ℝ → alphabet k b → ℝ := match b with
  | false => wordRow k
  | true => parityRow c

def mark (k : ℕ) (w : Env k) (i : Ix) : alphabet k i.1 :=
  let buf : Fin (2*k+1+1) → Word k := fun a => w (i.2 + a.val - k)
  match i.1 with
  | false => buf ⟨k,by omega⟩
  | true => (∑ j : Fin (k+1), (buf ⟨k-j.val,by omega⟩ j + buf ⟨k+1+j.val,by omega⟩ j) : ZMod 2)

def wordLaw (k : ℕ) : Measure (Word k) := (Fintype.card (Word k):ℝ≥0∞)⁻¹ • Measure.count
instance (k : ℕ) : IsProbabilityMeasure (wordLaw k) where
  measure_univ := by simp [wordLaw,Measure.count_apply_finite,ENNReal.inv_mul_cancel]
def iid (k : ℕ) : Measure (Env k) := Measure.infinitePi (fun _ : ℤ => wordLaw k)

/-- Explicit normalized conditional holding-time density in exponential age. -/
def dwell (k : ℕ) (c : ℝ) (b : Bool) (m : alphabet k b) : Measure ℝ≥0 :=
  let w := row k c b
  let mass := ∫ t : ℝ in Ioi 0, Real.exp (-t)*w t m
  ((volume.restrict (Ioi (0:ℝ))).map Real.toNNReal).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-(t:ℝ))*w t m/mass))
def siteLaw (k : ℕ) (c : ℝ) (w : Env k) (i : Ix) := dwell k c i.1 (mark k w i)

/-- A total expression; on all admissible parameters the true branch is proved in the bridge. -/
def productOrZero {ι S : Type*} [MeasurableSpace S] (μ : ι → Measure S) : Measure (ι → S) :=
  if h : ∀ i, IsProbabilityMeasure (μ i) then letI := h; Measure.infinitePi μ else 0

def indexed (k : ℕ) (c : ℝ) : Measure Holds := (iid k).bind (fun w => productOrZero (siteLaw k c w))
def slot (b : Bool) (n : ℤ) : Ix := let j := n+(if b then 1 else 0); (decide (j%2=1),j/2)
def center (b : Bool) (v : Holds) : Lengths := fun n => v (slot b n)
def atCross (k : ℕ) (c : ℝ) (b : Bool) := (indexed k c).map (center b)
def inside : Set Origin := {p | 0<p.2 ∧ p.2<(p.1 0:ℝ)}
def ordinary (k : ℕ) (c : ℝ) (b : Bool) := ((atCross k c b).prod (volume : Measure ℝ)).restrict inside
def edge (v : Lengths) : ℤ → ℝ
  | .ofNat n => ∑ j ∈ Finset.range n,(v j:ℝ)
  | .negSucc n => -(∑ j ∈ Finset.range (n+1),(v (Int.negSucc j):ℝ))
def paintAt (b : Bool) (p : Origin) (t : ℝ) : Bool :=
  decide (∃ n : ℤ, (slot b n).1=true ∧ edge p.1 n≤p.2+t ∧ p.2+t<edge p.1 (n+1))
def phaseFilm (k : ℕ) (c : ℝ) (b : Bool) : Measure (ℝ → Bool) := (ordinary k c b).map (paintAt b)
def film (k : ℕ) (c : ℝ) : Measure (ℝ → Bool) :=
  ((2:ℝ≥0∞)⁻¹) • phaseFilm k c false + ((2:ℝ≥0∞)⁻¹) • phaseFilm k c true
def target (k : ℕ) (c W : ℝ) : Measure (Icc 0 W → Bool) :=
  (film k c).map (fun f t => f ((t:ℝ)+0))

end C195Palomar.Ideal
end
end

/-! # The full six inequalities of Eq. (5) on the specified canonical law
This is one component of the headline Challenge. The signed Palm and proper-path
observables are separate requirements and are not asserted to follow from these rates. -/
@[expose] public section
noncomputable section
namespace C195Palomar
open MeasureTheory Set
open scoped ENNReal NNReal

def reach (k : ℕ) (v z : ℝ) := ((k:ℝ)+1)*v+(k:ℝ)*z
def width (k : ℕ) (u v z c : ℝ) := 2*reach k v z+u+Ideal.hi c+Real.log 2
def times (u v : ℝ) : Set ℝ≥0 := {t | u<(t:ℝ) ∧ (t:ℝ)≤v}
def expLaw : Measure ℝ≥0 :=
  ((volume.restrict (Ioi (0:ℝ))).map Real.toNNReal).withDensity (fun t => ENNReal.ofReal (Real.exp (-(t:ℝ))))
def theta (k : ℕ) (u v z : ℝ) :=
  expLaw (times u v)^(Finset.Icc (-(k:ℤ)) ((k:ℤ)+1)).card *
  expLaw (times 0 z)^((Finset.Icc (-(k:ℤ)) (k:ℤ)).erase 0).card
def gain (k : ℕ) (u v z c : ℝ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)⁻¹ * (ENNReal.ofReal u * (theta k u v z * ENNReal.ofReal (Real.exp (-(Ideal.hi c+Real.log 2)))))
def perGuard (k : ℕ) (u v z c : ℝ) := (gain k u v z c).toReal/u
def sigmaLower (k : ℕ) (u v z c : ℝ) :=
  (Ideal.hi c)^2*perGuard k u v z c*(gain k u v z c).toReal/64/2
def jumpLower (k : ℕ) (u v z c : ℝ) :=
  (Ideal.hi c)^2*u*(perGuard k u v z c)^2*(3*Real.log 3-2)/8
def peakLower (k : ℕ) (u v z c : ℝ) :=
  (Ideal.hi c)*(u*perGuard k u v z c)^2*Real.log (45/13)/256

def SixRates {W : ℝ} (I : Measure (Icc 0 W → Bool)) (ε s j p S J P : ℝ) : Prop :=
  (ENNReal.ofReal (s/ε) ≤ optCost I ε Model.diss ∧ optCost I ε Model.diss ≤ ENNReal.ofReal (S/ε)) ∧
  (ENNReal.ofReal (j/ε) ≤ optCost I ε Model.jumps ∧ optCost I ε Model.jumps ≤ ENNReal.ofReal (J/ε)) ∧
  (ENNReal.ofReal (p/ε^2) ≤ optCost I ε Model.peak ∧ optCost I ε Model.peak ≤ ENNReal.ofReal (P/ε^2))

/-- A single epsilon-dependent competitor, not three unrelated optimizing sequences. -/
structure SameWitness {W : ℝ} (I : Measure (Icc 0 W → Bool)) (ε S J P : ℝ) (M : Model) : Prop where
  movie : eventTV I (M.movie W) ≤ ENNReal.ofReal ε
  entropy : M.diss ≤ ENNReal.ofReal (S/ε)
  jumps : M.jumps ≤ ENNReal.ofReal (J/ε)
  peak : M.peak ≤ ENNReal.ofReal (P/ε^2)
  positive : let _:=M.finite; ∀ x,0<M.rates.π x
  bidirected : let _:=M.finite; ∀ x y, 0<M.rates.rate x y ↔ 0<M.rates.rate y x
  two_steps : let _:=M.finite; ∀ x y,0<M.rates.rate x y ∨ ∃ t,0<M.rates.rate x t ∧ 0<M.rates.rate t y
  occupancy : let _ := M.ms
    ∀ b t,M.path {f | M.label (f.val t)=b}=(1/2:ℝ≥0∞)
  coordinate_reverse : let _ := M.ms
    (((M.path.map Subtype.val).map (fun f t=>M.label (f t))).map (fun f t=>f (-t))) =
      (M.path.map Subtype.val).map (fun f t=>M.label (f t))

/-- The independent rate component, including the *literal* lower constants. -/
def CoreRatesClaim : Prop :=
  ∀ (k : ℕ) (c : ℝ), Real.log (3/2)≤c → ∀ (u v z τ : ℝ), 0<u → u<v →
  v≤Ideal.threshold (2^(k+1)) 1 → 0<z → 0<τ → τ<Ideal.lo c → z≤τ →
  ∃ S J P δ : ℝ,0<S ∧ 0<J ∧ 0<P ∧ 0<δ ∧
  (0<sigmaLower k u v z c ∧ 0<jumpLower k u v z c ∧ 0<peakLower k u v z c) ∧
  ∀ ε : ℝ,0<ε → ε≤δ →
  let I := Ideal.target k c (width k u v z c)
  SixRates I ε (sigmaLower k u v z c) (jumpLower k u v z c) (peakLower k u v z c) S J P ∧
  ∃ M : Model, SameWitness I ε S J P M

end C195Palomar
end
end

/-! # Coordinate-independent path, Palm, and signed parity measurements -/
@[expose] public section
noncomputable section
namespace C195Palomar.Obs
open MeasureTheory Set
open scoped ENNReal NNReal
open Classical
abbrev Film := Path Bool
def shift {S : Type*} (d : ℝ) (f : Path S) : Path S :=
  ⟨fun t=>f.1 (t+d),by
    intro t
    obtain ⟨⟨b,B,q⟩,a,A,y,p⟩ := f.2 (t+d)
    exact ⟨⟨b-d,by linarith,fun s ts sb=>q (s+d) (by linarith) (by linarith)⟩,
      a-d,by linarith,y,fun s h j=>p (s+d) (by linarith) (by linarith)⟩⟩
def leftConst {S : Type*} (f : Path S) (t : ℝ) (x : S) := ∃ a<t,∀ s,a<s→s<t→f.1 s=x
theorem leftExists {S : Type*} (f : Path S) (t : ℝ) : ∃ x,leftConst f t x := by
  obtain ⟨a,A,x,h⟩ := (f.2 t).2
  exact ⟨x,a,A,h⟩
def leftVal {S : Type*} (f : Path S) (t : ℝ) : S := (leftExists f t).choose
theorem leftUnique {S : Type*} {f : Path S} {t : ℝ} {x y : S} (hx : leftConst f t x) (hy : leftConst f t y) : x=y := by
  obtain ⟨a,A,h⟩ := hx
  obtain ⟨b,B,q⟩ := hy
  obtain ⟨s,hs,st⟩ := exists_between (max_lt A B)
  exact (h s ((le_max_left ..).trans_lt hs) st).symm.trans (q s ((le_max_right ..).trans_lt hs) st)
def reverseProper {S : Type*} (f : Path S) : Path S :=
  ⟨fun t=>leftVal f (-t),by
    intro t
    obtain ⟨a,at',L⟩ := (leftExists f (-t)).choose_spec
    obtain ⟨b,bt,R⟩ := (f.2 (-t)).1
    refine ⟨⟨-a,by linarith,?_⟩,⟨-b,by linarith,f.val (-t),?_⟩⟩
    · intro s ts sa
      rcases ts.eq_or_lt with e|e
      · rw [e]
      · apply leftUnique (leftExists f (-s)).choose_spec
        exact ⟨a,by linarith,fun v av vs=>L v av (by linarith)⟩
    · intro s bs st
      apply leftUnique (leftExists f (-s)).choose_spec
      exact ⟨-t,by linarith,fun v av vs=>R v av.le (by linarith)⟩⟩
def colorFilm {S : Type*} (d : S→Bool) (f : Path S) : Film :=
  ⟨d ∘ f.1,fun t=>by
    obtain ⟨⟨b,B,h⟩,a,A,x,q⟩ := f.2 t
    exact ⟨⟨b,B,fun s ts sb=>congrArg d (h s ts sb)⟩,a,A,d x,fun s as' st=>congrArg d (q s as' st)⟩⟩
def Jump {S : Type*} (f : Path S) (x e : S) (t : ℝ) := x≠e ∧ f.1 t=e ∧ leftConst f t x
def trueCount (f : Film) : ℝ := ({t∈Ioc 0 1 | Jump f false true t} : Set ℝ).ncard
def allJumps (f : Film) (a b : ℝ) := {t∈Ioc a b | ∃ x e, Jump f x e t}
def trueTicks (f : Film) (a b : ℤ) : Finset ℝ :=
  if h : (allJumps f a b).Finite then h.toFinset else ∅
def physicalSort (f : Film) (a b : ℤ) := (trueTicks f a b).sort
def physicalN (a b : ℤ) (f : Film) := (physicalSort f a b).length
def physicalAt (a b : ℤ) (i : ℕ) (f : Film) : ℝ := (physicalSort f a b).getD i 0
def physicalAfter (a b : ℤ) (i : ℕ) (f : Film) : Bool := if i<physicalN a b f then f.1 (physicalAt a b i f) else false
def physicalCenters (a b : ℤ) (l r : ℕ) (f : Film) : Finset ℕ :=
  (Finset.range (physicalN a b f)).filter fun i=>
    l ≤ i ∧ i+r < physicalN a b f ∧ physicalAt a b i f∈Ioc 0 1 ∧ physicalAfter a b i f=true
def physicalBlock (a b : ℤ) (l r i : ℕ) (f : Film) (j : Fin (l+r+1)) := physicalAt a b (i-l+j.val) f
def durations {k : ℕ} (t : Fin (k+1) → ℝ) (i : Fin k) := t i.succ-t i.castSucc
def nativeMarks (a b : ℤ) (l r : ℕ) (G : Set (Fin (l+r)→ℝ)) (f : Film) : ℝ :=
  ∑ i∈physicalCenters a b l r f, if durations (physicalBlock a b l r i f)∈G then 1 else 0
def fullMarks (l r : ℕ) (G : Set (Fin (l+r)→ℝ)) (f : Film) : ℝ := ⨆ m : ℕ,nativeMarks (-(m:ℤ)) ((m:ℤ)+1) l r G f
def wholeMean (V : Measure Film) (l r : ℕ) (G : Set (Fin (l+r)→ℝ)) := ∫ f,fullMarks l r G f ∂V

def readWord (k : ℕ) (t : ℝ) : Ideal.Word k :=
  if h : ∃ w : Ideal.Word k, Ideal.wordRow k t w=1 then h.choose else 0
abbrev flankDim (k : ℕ) := 2*(k+1)-1
def outwardA (k : ℕ) (j : Fin (k+1)) : Fin (flankDim k) := ⟨2*j.val,by have h:=j.isLt; unfold flankDim;omega⟩
def evenOutward (k : ℕ) : Set (Fin (flankDim k)→ℝ) := {v | (∑ j : Fin (k+1), readWord k (v (outwardA k j)) j)=0}
def binGate (k : ℕ) (D : Set ℝ) : Set (Fin ((2*(k+1)-1)+2*(k+1))→ℝ) :=
  let m:=k+1
  {v | (fun i : Fin (2*m-1) => v ⟨2*m-1-(i.val+1),by have h:=i.isLt; omega⟩)∈evenOutward k ∧
    (fun i : Fin (2*m-1) => v ⟨2*m-1+(i.val+1),by have h:=i.isLt; omega⟩)∈evenOutward k ∧ v ⟨2*m-1,by omega⟩∈D}
def parityBin (V : Measure Film) (k : ℕ) (D : Set ℝ) :=
  wholeMean V (2*(k+1)-1) (2*(k+1)) (binGate k D) / (∫ f,trueCount f ∂V)
def nonproduct (V : Measure Film) (k : ℕ) (c : ℝ) : Prop :=
  ¬∃ p : ℝ,0≤p ∧ parityBin V k (Ioc c (Ideal.hi c))=p*expLaw.real (times c (Ideal.hi c)) ∧
    parityBin V k (Ioc (Ideal.hi c) (Ideal.hi c+Real.log 2))=p*expLaw.real (times (Ideal.hi c) (Ideal.hi c+Real.log 2))

def telegraph : Measure (ℝ→Bool) :=
  let holds := Ideal.productOrZero (fun _ : ℤ=>expLaw)
  let origin := (holds.prod (volume : Measure ℝ)).restrict Ideal.inside
  (2:ℝ≥0∞)⁻¹ • origin.map (Ideal.paintAt false) + (2:ℝ≥0∞)⁻¹ • origin.map (Ideal.paintAt true)
def restrictFilm (τ : ℝ) (f : ℝ→Bool) (t : Icc 0 τ) := f t
def shortMovie (Q : Measure Film) (τ : ℝ) := Q.map (readWindow id 0 τ ∘ Subtype.val)
def signedIx (l : ℕ) (i : ℕ) := Ideal.slot true ((i:ℤ)-l)

/-- The coordinate sigma algebra covers the native local-J1 Borel sets as well. -/
structure IdealChecks (k : ℕ) (c τ : ℝ) (Q : Measure Film) : Prop where
  exact : Q.map Subtype.val=Ideal.film k c
  uniqueLift : ∀ Q' : Measure Film,Q'.map Subtype.val=Ideal.film k c → Q'=Q
  stationary : ∀ a : ℝ,MeasurePreserving (shift a) Q Q
  reverse : Q.map reverseProper=Q
  ergodic : ∀ E : Set Film,MeasurableSet E→(∀ a : ℝ,shift a ⁻¹' E=ᵐ[Q] E)→Q E=0 ∨ Q E=1
  short : shortMovie Q τ = telegraph.map (restrictFilm τ)
  correlated : nonproduct Q k c
  signedPalm : ∀ (l r : ℕ) (I : Finset (Fin (l+r))) (E : Fin (l+r) → Set ℝ),
    (∀ i,MeasurableSet (E i))→
    (I.card≤2*(k+1) ∨ ∃ b : Bool,∀ i∈I,(signedIx l i.val).1=b)→
    (2:ℝ≥0∞)*ENNReal.ofReal (wholeMean Q l r ((I : Set (Fin (l+r))).pi E))=
      ∏ i∈I,expLaw ((fun t : ℝ≥0=>(t:ℝ)) ⁻¹' E i)

end C195Palomar.Obs
end
end

/-! # Observable stationary CTMC directional Palm law
The eventwise formula pins the normalized anchored law to the actual trajectory. No
independent probability measure can be selected simply for its exponential marginals. -/
@[expose] public section
noncomputable section
namespace C195Palomar.Obs
open MeasureTheory Set
open scoped ENNReal NNReal
open Classical
variable {X : Type*}
def ingress (d : X→Bool) (f : Path X) (t : ℝ) := ∃ x e, d x=false ∧ d e=true ∧ Jump f x e t
def counted (d : X→Bool) (B : Set (Path X)) (f : Path X) : ℝ≥0∞ :=
  ({t | t∈Ico (0:ℝ) (0+1) ∧ ingress d f t ∧ shift t f∈B} : Set ℝ).ncard
def intoColor (d : X→Bool) (b : Bool) : X→Bool := if b then d else fun x=>!(d x)
def moves (fw : Bool) (t s : ℝ) := if fw then t<s else s<t
def nearest (d : X→Bool) (fw : Bool) (f : Path X) (t s : ℝ) :=
  ingress d f s ∧ moves fw t s ∧ ∀ u,ingress d f u → moves fw t u → ¬moves fw u s
def hop (d : X→Bool) (fw : Bool) (p : ℝ × Path X) : ℝ :=
  if h : ∃ s,nearest d fw p.2 p.1 s then h.choose else p.1
def walk (d : X→Bool) (n : ℕ) (p : ℝ × Path X) : ℝ := ((fun t=>hop d false (t,p.2))^[n]) p.1
def previous (d : X→Bool) (n : ℕ) (p : ℝ × Path X) : ℝ :=
  if n%2=0 then walk d (n/2) p else hop (fun x=>!(d x)) false (walk d (n/2) p,p.2)
def inspected (b : Bool) : List (Option (Set ℝ)) → List Bool
  | [] => []
  | none :: es => inspected (!b) es
  | some _ :: es => b :: inspected (!b) es
def expBand (E : Set ℝ) : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ),if r∈E then ENNReal.ofReal (Real.exp (-r)) else 0
def seek (R a : ℝ) (m : ℝ→Bool) (b : Bool) : ℝ :=
  ⨅ q : ℚ, if 0≤(q:ℝ) ∧ (q:ℝ)<R ∧ a<(q:ℝ) ∧ m q=b then (q:ℝ) else R
abbrev Band := ℝ × Set ℝ
def hits (T : ℝ) (m : ℝ→Bool) (a : ℝ) (y : Bool) : List Band → Prop
  | [] => True
  | q::l => let s:=seek T a m (!y)
            s<T ∧ s-a∈q.2 ∧ s-a≤q.1 ∧ hits T m s (!y) l
def complete (a : ℝ) (y : Bool) (E : List (Set ℝ)) : Set (ℝ→Bool) :=
  ⋃ n : ℕ, let capped : List Band := E.map (fun e=>((n:ℝ),e))
           {m | hits (a+(capped.map Prod.fst).sum+n+1) m a y capped}

structure MeasuredChecks (M : Model) (k : ℕ) (τ ε : ℝ) : Prop where
  reverse : let _ := M.ms; let Q:=M.path.map (colorFilm M.label)
    Q.map reverseProper=Q
  directional : let _ := M.ms; ∀ b,let Q:=M.path.map (colorFilm (intoColor M.label b))
    Integrable trueCount Q ∧ (∫ f,trueCount f ∂Q)=(1/2:ℝ)
  short : eventTV (telegraph.map (restrictFilm τ)) (M.movie τ)≤ENNReal.ofReal ε
  signedPalm : let _ := M.ms; ∀ _seed : M.X, ∀ b,
    ∃ P : Measure (Path M.X), IsProbabilityMeasure P ∧
    (∀ B : Set (Path M.X),MeasurableSet B → P B=(2:ℝ≥0∞)*∫⁻ f,counted (intoColor M.label b) B f ∂M.path) ∧
    ∀ (before : ℕ) (E : List (Option (Set ℝ))), (∀ e,some e∈E→MeasurableSet e) →
      let e:=if before%2=0 then b else !b
      (inspected e E).length≤2*(k+1) ∨ (∃ q,∀ r∈inspected e E,r=q) →
      P {f | (fun t=>M.label ((shift (previous (intoColor M.label b) before (0,f)) f).val t))
        ∈ complete 0 e (E.map (fun x=>x.getD univ))} = (E.map (fun x=>x.elim 1 expBand)).prod

end C195Palomar.Obs
end
end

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
end
end

/-! # Independent full headline target -/
public theorem C195Palomar.frozenRateWithExactObservables : C195Palomar.Obs.FullClaim := by
  sorry
