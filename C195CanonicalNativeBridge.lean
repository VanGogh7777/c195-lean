/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalNative
public import C195CanonicalPalmBridge
public import C195CanonicalCostBridge

/-! # Transport measured directional Palm, proper-path reversal and short-movie checks. -/
@[expose] public section
noncomputable section
namespace C195Palomar.Obs
open MeasureTheory Set
open scoped ENNReal NNReal
open A62U12.Ideal A62U12.Family A62U12.Physical A62U12.Path A62U12.Palm U12FiniteWitness
variable {X : Type*} [Fintype X]

theorem hop_eq (d : X→Bool) (fw : Bool) (p : ℝ×Path X) : hop d fw p=U12B182.hop d fw p := by
  classical
  by_cases h : U12B182.ahead d fw p.2 p.1
  · have q : ∃ s,nearest d fw p.2 p.1 s := U12B182.nearest_exists d fw p.2 p.1 h
    simp only [hop,dite_eq_left q,U12B182.hop,dite_eq_left h]
    exact U12B182.nearest_unique q.choose_spec (U12B182.nearest_exists d fw p.2 p.1 h).choose_spec
  · have q : ¬∃ s,nearest d fw p.2 p.1 s := by
      rintro ⟨s,a,b,_⟩; exact h ⟨s,a,b⟩
    simp only [hop,dite_eq_right q,U12B182.hop,dite_eq_right h]

theorem walk_eq (d : X→Bool) (n : ℕ) (p : ℝ×Path X) : walk d n p=U12B182.walk d false n p := by
  have h : (fun t=>hop d false (t,p.2)) = (fun t=>U12B182.hop d false (t,p.2)) :=
    funext fun t=>hop_eq d false (t,p.2)
  exact congrArg (fun f : ℝ→ℝ => f^[n] p.1) h

theorem previous_eq (d : X→Bool) (n : ℕ) (p : ℝ×Path X) :
    previous d n p=C195.WitnessExact.previousPhase d n p := by
  by_cases e : n%2=0
  · simp only [previous,C195.WitnessExact.previousPhase,ite_eq_left e]
    exact walk_eq d _ p
  · simp only [previous,C195.WitnessExact.previousPhase,ite_eq_right e,U12B182.toOuter,U12B182.composePoint]
    rw [C195.WitnessExact.opposite_involution d]
    exact (hop_eq _ _ _).trans (congrArg (fun t=>U12B182.hop (A62U12.Ideal.opp d) false (t,p.2)) (walk_eq d _ p))

theorem hits_eq (R : ℝ) (m : ℝ→Bool) (a : ℝ) (y : Bool) (E : List Band) :
    hits R m a y E=A62U12.Ideal.hits R m a y E := by
  induction E generalizing a y with
  | nil => rfl
  | cons e E ih => simp only [hits,A62U12.Ideal.hits,ih]; rfl

theorem complete_eq : complete=U12FiniteWitness.completeBandEvent := by
  funext a b E
  unfold complete U12FiniteWitness.completeBandEvent
  simp_rw [hits_eq]; rfl

theorem inspected_eq (b : Bool) (E : List (Option (Set ℝ))) : inspected b E=U12FiniteWitness.inspectedColors b E := by
  induction E generalizing b with
  | nil => rfl
  | cons e E ih => cases e <;> simp only [inspected,U12FiniteWitness.inspectedColors,ih]

private theorem nativeAnchor_readback {k : ℕ} {c : ℝ} {hc : Real.log (3/2)≤c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine))) [IsProbabilityMeasure H]
    (law : A62U12.Path.hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (seed : Site T.machine) (b : Bool) (B : Set (RegularPath (Site T.machine))) (mB : MeasurableSet B) :
    C195.WitnessExact.physicalPalm T H law seed b B =
      (2:ℝ≥0∞)*∫⁻ f,counted (intoColor T.color b) B f ∂H := by
  unfold C195.WitnessExact.physicalPalm
  rw [smul_apply, smul_eq_mul]
  exact congrArg (fun u : ℝ≥0∞ => 2*u) (U12B191.sampledAnchor_apply (C195.JoinedRates.tierRival T)
    H (C195.WitnessExact.tier_rival_law T H law) seed (C195.WitnessExact.intoColor T b) mB)

theorem measured_proved {k : ℕ} {c : ℝ} {hc : Real.log (3/2)≤c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    (pH : IsProbabilityMeasure H)
    (law : A62U12.Path.hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (τ ε : ℝ) (N : @C195.WitnessExact.NativeChecks k c hc T H pH law τ ε) :
    MeasuredChecks (CostBridge.fromNative (C195.JoinedRates.exactNativeModel T H pH law)) k τ ε := by
  let _ : IsProbabilityMeasure H := pH
  refine ⟨N.correctReverse,N.actualDirectionalRate,?_,?_⟩
  · rw [tele_eq]
    exact N.shortMovie
  · dsimp only [CostBridge.fromNative,C195.JoinedRates.exactNativeModel]
    intro seed b
    refine ⟨C195.WitnessExact.physicalPalm T H law seed b,N.palmNormalized seed b,?_,?_⟩
    · intro B mB
      exact nativeAnchor_readback T H law seed b B mB
    · intro before E mE
      let e:=if before%2=0 then b else !b
      change ((inspected e E).length≤2*(k+1) ∨ ∃ q,∀ r∈inspected e E,r=q) → _
      intro h
      change (C195.WitnessExact.physicalPalm T H law seed b) {f : RegularPath (Site T.machine) |
        (fun t=>T.color ((shift (previous (intoColor T.color b) before (0,f)) f).val t)) ∈
        complete 0 e (E.map (fun x=>x.getD univ))} = (E.map (fun x=>x.elim 1 expBand)).prod
      simp_rw [previous_eq]
      rw [complete_eq]
      exact N.signedPalm seed b before E mE (by simpa only [inspected_eq] using h)

#print axioms measured_proved
end C195Palomar.Obs
