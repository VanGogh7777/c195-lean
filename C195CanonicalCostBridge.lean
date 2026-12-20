/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalCost
public import LeanPool.BinaryMovieApproximation.WitnessExact

/-! The native-to-canonical cost layer is bidirectional and preserves the unrestricted infima.
This bridge is Solution-side only: the standalone canonical source never imports this file. -/

@[expose] public section
noncomputable section
namespace C195Palomar
open MeasureTheory Set
open scoped ENNReal NNReal

namespace CostBridge
variable {X : Type*} [Fintype X]

def toRates (C : Rates X) : U12B145.StationaryRates X :=
  ⟨C.π, C.rate, C.weight_nonneg, C.total, C.nonneg, C.diagonal, C.stationary⟩

def ofRates (C : U12B145.StationaryRates X) : Rates X :=
  ⟨C.π, C.rate, C.weight_nonneg, C.total, C.nonneg, C.diagonal, C.stationary⟩

theorem step_eq [DecidableEq X] (C : Rates X) (p : Option (ℝ × X)) (t : ℝ) (j : X) :
    step C p t j = U12B145.rawStep (toRates C) p t j := by
  cases p with
  | none => rfl
  | some q => cases q; rfl

theorem frames_eq [DecidableEq X] (C : Rates X) (F : ℝ → Set X) (p : Option (ℝ × X))
    (l : List ℝ) : frames C F p l = U12B145.rawFrames (toRates C) F p l := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih => simp only [frames, U12B145.rawFrames, step_eq, ih]

theorem law_iff [DecidableEq X] [MeasurableSpace X] (C : Rates X) (P : Measure (ℝ → X)) :
    hiddenLaw C P ↔ U12B145.rawHiddenLaw (toRates C) P := by
  constructor
  · intro h l hl F
    exact (h l hl F).trans (frames_eq C F none l)
  · intro h l hl F
    exact (h l hl F).trans (frames_eq C F none l).symm

def toNative (m : Model) : C195.JoinedRates.Competitor where
  X := m.X
  finite := m.finite
  dec := m.dec
  ms := m.ms
  single := m.single
  rates := @toRates m.X m.finite m.rates
  path := m.path
  prob := m.prob
  law := by
    let _ := m.finite
    let _ := m.dec
    let _ := m.ms
    exact (law_iff m.rates _).mp m.law
  label := m.label

def fromNative (m : C195.JoinedRates.Competitor) : Model where
  X := m.X
  finite := m.finite
  dec := m.dec
  ms := m.ms
  single := m.single
  rates := @ofRates m.X m.finite m.rates
  path := m.path
  prob := m.prob
  law := by
    let _ := m.finite
    let _ := m.dec
    let _ := m.ms
    exact (law_iff (ofRates m.rates) _).mpr m.law
  label := m.label

theorem to_from (m : C195.JoinedRates.Competitor) : toNative (fromNative m) = m := rfl
theorem from_to (m : Model) : fromNative (toNative m) = m := rfl

theorem movie_eq (m : Model) (W : ℝ) : m.movie W = (toNative m).movie W := rfl
private theorem costCases {p q : Prop} {dp : Decidable p} {dq : Decidable q} {a b a' b' : ℝ≥0∞}
    (h : p ↔ q) (ha : a=a') (hb : b=b') :
    @ite _ p dp a b = @ite _ q dq a' b' := by
  cases dp <;> cases dq <;> simp_all

theorem diss_eq (m : Model) : m.diss = (toNative m).diss := by
  unfold Model.diss C195.JoinedRates.Competitor.diss U12B145.extendedEntropy
  exact costCases Iff.rfl rfl rfl
theorem diss_from (m : C195.JoinedRates.Competitor) : (fromNative m).diss = m.diss :=
  (diss_eq (fromNative m)).trans (congrArg C195.JoinedRates.Competitor.diss (to_from m))

theorem jumps_eq (m : Model) : m.jumps = (toNative m).jumps := rfl
theorem peak_eq (m : Model) : m.peak = (toNative m).peak := rfl

/-- The feasible class and the objective are preserved in both directions, including infinity. -/
theorem optimum_eq {W : ℝ} (I : Measure (Icc 0 W → Bool)) (ε : ℝ)
    (c : C195.JoinedRates.Competitor → ℝ≥0∞) :
    optCost I ε (fun m => c (toNative m)) = C195.JoinedRates.optCost I ε c := by
  apply le_antisymm
  · refine le_iInf fun m => ?_
    exact iInf_le (fun u : {z : Model // eventTV I (z.movie W) ≤ ENNReal.ofReal ε} =>
      c (toNative u.val)) ⟨fromNative m.val, m.property⟩
  · refine le_iInf fun m => ?_
    exact iInf_le (fun u : {z : C195.JoinedRates.Competitor //
      A62U12.Ideal.eventTV I (z.movie W) ≤ ENNReal.ofReal ε} => c u.val)
      ⟨toNative m.val, m.property⟩

theorem all_three_optima {W : ℝ} (I : Measure (Icc 0 W → Bool)) (ε : ℝ) :
    optCost I ε Model.diss = C195.JoinedRates.optCost I ε C195.JoinedRates.Competitor.diss ∧
    optCost I ε Model.jumps = C195.JoinedRates.optCost I ε C195.JoinedRates.Competitor.jumps ∧
    optCost I ε Model.peak = C195.JoinedRates.optCost I ε C195.JoinedRates.Competitor.peak := by
  have s:=optimum_eq I ε C195.JoinedRates.Competitor.diss
  have j:=optimum_eq I ε C195.JoinedRates.Competitor.jumps
  have p:=optimum_eq I ε C195.JoinedRates.Competitor.peak
  simpa only [←diss_eq,←jumps_eq,←peak_eq] using And.intro s (And.intro j p)

end CostBridge
end C195Palomar
