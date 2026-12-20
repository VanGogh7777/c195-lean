/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalFull
public import C195CanonicalNativeBridge

/-! # Full private solution for the independently stated C195 headline -/
@[expose] public section
noncomputable section
namespace C195Palomar.Obs
open MeasureTheory Set
open scoped ENNReal NNReal
open A62U12.Ideal A62U12.Family A62U12.Physical A62U12.Path A62U12.Palm U12FiniteWitness
variable {k : ℕ} {c : ℝ} {hc : Real.log (3/2)≤c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    (pH : IsProbabilityMeasure H)
    (law : A62U12.Path.hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
local notation "M" => CostBridge.fromNative (C195.JoinedRates.exactNativeModel T H pH law)

theorem cross_eq (x y : Site T.machine) : cross M x y = A62U12.Physical.cross T.machine x y :=
  C195.WitnessExact.native_cross_exact T x y

theorem sum_color (b : Bool) (f : Site T.machine→ℝ≥0∞) :
  (∑ x : Site T.machine,if T.color x=b then f x else 0)=∑ w : Buffer k,∑ l,∑ i, f ⟨((b,w),l),i⟩ := by
  classical
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  cases b <;> simp [NativeWordTier.color]

theorem chrono_eq (b : Bool) (a : ℝ) (E : List (Set ℝ)) :
    chronological M b a E=∑ w : Buffer k,∑ l,∑ i, ENNReal.ofReal
      (2*∑ z : Site T.machine, A62U12.Physical.rho T.machine z *
        A62U12.Physical.cross T.machine z ⟨((b,w),l),i⟩) *
      A62U12.Ideal.pinned (C195.JoinedRates.tierRival T) H a ⟨((b,w),l),i⟩
        (observeReg T.color ⁻¹' completeBandEvent a b E) := by
  let f (x : Site T.machine) := ENNReal.ofReal
    (2*∑ z : Site T.machine, A62U12.Physical.rho T.machine z*A62U12.Physical.cross T.machine z x) *
    A62U12.Ideal.pinned (C195.JoinedRates.tierRival T) H a x
      (observeReg T.color ⁻¹' completeBandEvent a b E)
  have cg (x : Site T.machine) :
      (∑ z : Site T.machine,A62U12.Physical.rho T.machine z*cross M z x) =
      ∑ z : Site T.machine,A62U12.Physical.rho T.machine z*A62U12.Physical.cross T.machine z x :=
    Finset.sum_congr rfl fun z _ => congrArg (fun u=>A62U12.Physical.rho T.machine z*u) (cross_eq T H pH law z x)
  have ce : complete a b E = completeBandEvent a b E := congrFun (congrFun (congrFun complete_eq a) b) E
  refine Eq.trans (b:=∑ x : Site T.machine,if T.color x=b then f x else 0) ?_ (sum_color T b f)
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun v : ℝ≥0∞ => if T.color x=b then v else 0)
  exact congrArg₂ (·*·) (congrArg (fun v : ℝ=>ENNReal.ofReal (2*v)) (cg x))
    (congrArg (fun D : Set (ℝ→Bool) => A62U12.Ideal.pinned (C195.JoinedRates.tierRival T) H a x (observeReg T.color ⁻¹' D)) ce)

theorem tapeGate_eq (D : Set ℝ) : tapeGate k D=U12FiniteWitness.nativeParityTapeGate k D := by
  unfold tapeGate binGate evenOutward
  simp_rw [word_eq]; rfl

theorem additional_proved (W ε : ℝ) (E : C195.JoinedRates.WitnessExtras T H W ε) :
    AdditionalChecks M k c W ε := by
  let _ : IsProbabilityMeasure H := pH
  refine ⟨?_,?_,?_,?_⟩
  · intro b
    refine Eq.trans ?_ (E.crossingFlux b)
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (fun r : ℝ=> if T.color x=b then (C195.JoinedRates.tierRates T).π x*r else 0)
      (Finset.sum_congr rfl fun y _ => cross_eq T H pH law x y)
  · intro Es b a ha elig meas
    exact (chrono_eq T H pH law b a _).trans (E.palm Es b a ha (by simpa only [inspected_eq] using elig) meas)
  · let D := U12FiniteWitness.actualDwellTape k (s2 k c hc) T.depth (2^(4*T.depth))
      (minMass_pos k) T.guarantees (s2_cal k c hc) (gateDepth k) false
    refine ⟨D,inferInstance,?_,?_⟩
    · intro Es meas a ha
      apply Eq.trans (b:=_) _ (chrono_eq T H pH law false a (List.ofFn Es)).symm
      exact U12FiniteWitness.actual_tape_from_crossings k (s2 k c hc) T.depth (2^(4*T.depth))
        (minMass_pos k) T.guarantees (s2_cal k c hc) (by positivity) T.mass_one
        H (C195.WitnessExact.tier_rival_law T H law) (gateDepth k) Es false a ha meas
    · unfold tapeCorrelated
      simp only [tapeGate_eq]
      exact E.nonproduct
  · intro t ht htc htw
    rw [tele_eq]
    exact E.shortMovie t ht htc htw

theorem fullClaim_proved : FullClaim := by
  intro k c hc u v z τ hu hv hcut hz hτ hτlo hzτ
  obtain ⟨_,S,J,P,δ,hS,hJ,hP,hδ,hpos,bounds⟩ :=
    C195.WitnessExact.frozenRateWithExactObservables k c hc u v z τ hu hv hcut hz hτ hτlo hzτ
  refine ⟨⟨U12B303.idealPath k c hc,U12B303.idealPath_prob k c hc,idealChecks_proved k c hc τ hτ.le hτlo.le⟩,
    S,J,P,δ,hS,hJ,hP,hδ,hpos,?_⟩
  intro ε hε small
  dsimp only
  rw [Ideal.target_eq k c hc]
  obtain ⟨es,ej,ep,T,H,pH,law,movie,s,j,p,rev,extra,N⟩ := bounds ε hε small
  let nativeModel := C195.JoinedRates.exactNativeModel T H pH law
  refine ⟨?_,CostBridge.fromNative nativeModel,⟨movie,(CostBridge.diss_from nativeModel).le.trans s,j,p,extra.positive,extra.bidirected,extra.reach,N.occupancy,rev⟩,
    measured_proved T H pH law τ ε N,additional_proved T H pH law _ _ extra⟩
  unfold SixRates
  obtain ⟨Ds,Dj,Dp⟩ := CostBridge.all_three_optima (C195.JoinedRates.targetMovie k c hc (width k u v z c)) ε
  rw [Ds,Dj,Dp]
  exact ⟨es,ej,ep⟩

#print axioms fullClaim_proved
end C195Palomar.Obs
