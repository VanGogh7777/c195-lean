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
