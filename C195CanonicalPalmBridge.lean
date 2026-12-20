/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalPalm
public import C195CanonicalMovieBridge

/-! # Match the observable side against the native full theorem on its actual law. -/
@[expose] public section
noncomputable section
namespace C195Palomar.Obs
open MeasureTheory Set
open scoped ENNReal NNReal

theorem trueTicks_eq : trueTicks=U12B209.trueTicks := by
  funext f a b
  have h : (allJumps f a b).Finite := U12B206.allJumps_finite f a b
  simp only [trueTicks,dite_eq_left h]; rfl

theorem wholeMean_eq : wholeMean=U12B216.wholeMean := by
  unfold wholeMean fullMarks nativeMarks physicalCenters physicalAfter physicalBlock physicalAt physicalN physicalSort
  rw [trueTicks_eq]; rfl

theorem word_eq (k : ℕ) (t : ℝ) : readWord k t=U12B314.readWord k t := by
  have h : ∃ w : Ideal.Word k, Ideal.wordRow k t w=1 := U12B314.has_read_word k t
  simp only [readWord,dite_eq_left h]; rfl

theorem bin_eq (Q : Measure Film) (k : ℕ) (D : Set ℝ) :
    parityBin Q k D = U12B220.observedBin Q (k:=k+1) (by omega) (U12B314.evenOutward k) D (∫ f,U12B206.trueCount f ∂Q) := by
  unfold parityBin binGate evenOutward
  rw [wholeMean_eq]
  simp_rw [word_eq]; rfl

theorem nonprod_eq (k c hc) : nonproduct (U12B303.idealPath k c hc) k c ↔ C195.WitnessExact.idealPhysicalNonproduct k c hc := by
  let V : Measure Film := U12B303.idealPath k c hc
  have early := bin_eq V k (Ioc c (Ideal.hi c))
  have late := bin_eq V k (Ioc (Ideal.hi c) (Ideal.hi c+Real.log 2))
  constructor
  · intro h e
    obtain ⟨p,p0,a,b⟩:=e
    exact h ⟨p,p0,early.trans a,late.trans b⟩
  · intro h e
    obtain ⟨p,p0,a,b⟩:=e
    exact h ⟨p,p0,early.symm.trans a,late.symm.trans b⟩

theorem tele_eq : telegraph=U12FiniteWitness.equilibriumUnitTelegraph := by
  have w : expLaw = A62U12.Ideal.expLaw := rfl
  unfold telegraph
  rw [w,Ideal.productOrZero_eq]; rfl

theorem pathMeasure_eq_of_coordinates {P Q : Measure Film} (h : P.map Subtype.val=Q.map Subtype.val) : P=Q := by
  ext E hE
  obtain ⟨D,hD,rfl⟩ := hE
  have z:=congrArg (fun m : Measure (ℝ → Bool) => m D) h
  simpa only [Measure.map_apply measurable_subtype_coe hD] using z

theorem idealChecks_proved (k c hc τ) (p : 0≤τ) (small : τ≤Ideal.lo c) :
    IdealChecks k c τ (U12B303.idealPath k c hc) := by
  have h:=C195.WitnessExact.ideal_checks k c hc τ p small
  refine ⟨?_,?_,h.stationarity,h.correctReverse,?_,?_,(nonprod_eq k c hc).mpr h.nativeNonproduct,?_⟩
  · rw [Ideal.film_eq k c hc]
    exact h.sameFilm
  · intro Q' hQ
    apply pathMeasure_eq_of_coordinates
    exact hQ.trans ((Ideal.film_eq k c hc).trans h.sameFilm.symm)
  · intro E m inv
    exact C195.WitnessExact.ideal_ergodic_actual k c hc m inv
  · rw [tele_eq]
    exact h.shortMovie
  · intro l r I E e j
    rw [wholeMean_eq]
    exact h.signedPalm l r I E e j

#print axioms idealChecks_proved
end C195Palomar.Obs
