/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalEq5
public import C195CanonicalCostBridge
public import C195CanonicalMovieBridge

/-! # Solution-side bridge of the actual native headline to the independent rate component. -/
@[expose] public section
noncomputable section
namespace C195Palomar
open MeasureTheory Set
open scoped ENNReal NNReal

theorem coreRates_proved : CoreRatesClaim := by
  intro k c hc u v z τ hu hv hcut hz hτ hτlo hzτ
  obtain ⟨_,S,J,P,δ,hS,hJ,hP,hδ,hpos,bounds⟩ :=
    C195.WitnessExact.frozenRateWithExactObservables k c hc u v z τ hu hv hcut hz hτ hτlo hzτ
  refine ⟨S,J,P,δ,hS,hJ,hP,hδ,hpos,?_⟩
  intro ε hε small
  dsimp only
  rw [Ideal.target_eq k c hc]
  obtain ⟨es,ej,ep,T,H,pH,law,movie,s,j,p,rev,extra,N⟩ := bounds ε hε small
  let M := C195.JoinedRates.exactNativeModel T H pH law
  refine ⟨?_,CostBridge.fromNative M,⟨movie,(CostBridge.diss_from M).le.trans s,j,p,extra.positive,extra.bidirected,extra.reach,N.occupancy,rev⟩⟩
  unfold SixRates
  obtain ⟨Ds,Dj,Dp⟩ := CostBridge.all_three_optima (C195.JoinedRates.targetMovie k c hc (width k u v z c)) ε
  rw [Ds,Dj,Dp]
  exact ⟨es,ej,ep⟩

#print axioms coreRates_proved
end C195Palomar
