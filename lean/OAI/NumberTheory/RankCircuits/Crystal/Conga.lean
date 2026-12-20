module
public import OAI.NumberTheory.RankCircuits.Crystal.Shade
public import OAI.NumberTheory.RankCircuits.Crystal.Reed
public import OAI.NumberTheory.RankCircuits.Crystal.Whirl
public import OAI.NumberTheory.RankCircuits.Lantern.Passive

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

open Igneous Leaf


variable (E : EC.Env) {a b : Duet}

@[internal] def drum : Packet E ⟶ᵢ Dummy E := ★(Wire.drum)
@[internal] def jacket : Packet E ⟶ᵢ Packet E := ★(Wire.jacket)

lemma jacket_complete : hSeparate (drum E) (jacket E) := by
  standardize; exact Wire.jacket_complete

lemma jacket_indep : hIndep (drum E) (jacket E) := by
  standardize; exact Wire.drum_quality.2

lemma jacket_letters : hFactors (letterbook E) (jacket E) := by
  standardize; exact Wire.lines_jacket

lemma jacket_codon : hFactors (codon E) (jacket E) := by
  standardize
  intro x y e
  have e' := congrArg (fun t => (t.1,t.2.1)) e
  exact e'

@[internal] def reed (h : Adjacent a b) : Packet E ⟶ᵢ Dummy E := ★(Wire.reed h)

@[internal] def core (h : Adjacent a b) : Packet E ⟶ᵢ Letters E := ★(Wire.core h)
@[internal] def flaglet (h : Adjacent a b) : Packet E ⟶ᵢ Panel E :=
  ★(fun x => Wire.header (Wire.reed h x))

@[internal] def swing (h : Adjacent a b) : HPerm (Actor E) :=
  steer ★[u := job E](Wire.swing h u)

variable (h : Adjacent a b)

lemma core_reed : hIndep (core E h) (reed E h) := by
  standardize; exact Wire.core_reed _

lemma reed_letters : hFactors (reed E h) (letterbook E) := by
  standardize; exact Wire.reed_lines _

lemma flaglet_letters : hFactors (flaglet E h) (letterbook E) := by
  standardize
  exact fun _ _ e => congrArg Wire.header (Wire.reed_lines _ e)

lemma core_same : hSame (joint (core E h) (reed E h)) (letterbook E) := by
  standardize
  exact ⟨fun _ _ e => Prod.ext (Wire.core_lines _ e) (Wire.reed_lines _ e),
    Wire.lines_core _⟩

lemma drum_stow (k) : Stows k (drum E) := by
  standardize; intro _ _ _ _; rfl

lemma jacket_stow (k) : Stows k (jacket E) := by
  standardize; intro ρ _ x y
  change (Rack.advance ρ (Wire.jacket x) = Rack.advance ρ (Wire.jacket y)) ↔ _
  exact Equiv.apply_eq_iff_eq ..

lemma pilot_stow (k) : Stows k (pilot E) := by
  standardize; intro _ _ _ _; rfl

lemma pilot_entropy : hH (pilot E) = hlog (((stepN E:ℝˢ)^12)) := by
  standardize
  have w : ∀ {r : Rack} {u : EC.Job E}, Uniform (Wire.pilot (r := r) (u := u)) :=
    Wire.drum_quality.1.comp ((Uniform.equiv _).comp .fst)
  rw [Uniform.H_eq w]
  simp [Wire.Header]

@[internal] def Away (d : Duet) (k : Row) := ∀ i, duetRow d i ≠ k

@[internal] def Thin (k : Row) (ρ : Registry E) := ∀ i, ifst i ≠ k → ρ i = 0

@[internal] def Sidecar (k : Row) (σ : HPerm (Cell E)) :=
  ∀ ρ, Thin E k ρ → σ * cellShift ρ = cellShift ρ * σ

lemma steer_parallel {k σ} (hp : Sidecar E k σ) : Parallel k (steer σ) := by
  standardize with hp
  intro x hx; apply Equiv.ext; rintro ⟨t,c⟩
  exact Prod.ext rfl (DFunLike.congr_fun (hp _ (hx t)) c)

variable {E}
lemma Thin.flat {k ρ} (g : Thin E k ρ) (e : Away a k) : FlatOn a ρ :=
  (flatOn_iff ..).mpr (fun i _ => g _ (by simpa using e i))

lemma spiral_parallel {k} (e : Away a k) (f : CoupleAut E) :
    Parallel k (spiral a f) :=
  steer_parallel E fun _ g => (spin_flat _ _ _ (g.flat e)).eq

lemma swing_parallel {k} (ea : Away a k) (eb : Away b k) :
    Parallel k (swing E h) := by
  unfold swing; apply steer_parallel
  intro ρ g
  have ha := g.flat ea
  have hb := g.flat eb
  standardize with ha hb
  exact (Wire.swing_flat _ _ ha hb).eq

lemma reed_advance {k} (ea : Away a k) (ρ) (g : Thin E k ρ) (x) :
    reed E h (advance ρ x) = reed E h x := by
  have e := g.flat ea
  standardize with e
  rw [Wire.reed,Wire.flat_note _ e]; rfl

variable (E)
lemma reed_stow {k} (ea : Away a k) : Stows k (reed E h) := by
  have e := reed_advance (E:=E) h ea
  standardize with e
  intro ρ g x y; rw [e _ g, e _ g]

lemma flaglet_stow {k} (ea : Away a k) : Stows k (flaglet E h) := by
  have e := reed_advance (E:=E) h ea
  standardize with e
  intro ρ g x y
  dsimp only; rw [e _ g, e _ g]

end OAI.NumberTheory.RankCircuits.Crystal.Deck
