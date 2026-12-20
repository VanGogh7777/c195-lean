/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalPalm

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
