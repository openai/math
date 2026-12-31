module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Footwell
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Scores.Transverse
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Joint casts

A single pad on both sides of Scores. Show the cube responses
give the simultaneous up and onto steps throughout a supplementary
probe.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Rees DG _root_.CategoryTheory Filter Topology
open scoped Ac

set_option autoImplicit false

variable {S : Type} [SmallCategory S]
    {ι : Type} {d : ι → ℕ} {H : Heart}
    {u : S → Probe.Line ℚ d → Prop}

variable {C : Ac.{0}}
  {T V J : Type} [SmallCategory J]

structure Act (x : J → C) where
  act {a b} (f : a ⟶ b) : Mor (x a) (x b)
  ident (a) : act (𝟙 a) = aid _
  run {a b c} (f : a ⟶ b) (g : b ⟶ c) : act (f ≫ g) = act f ≫ₐ act g

abbrev Act.text {x : J → C} (r : Act x) : J ⥤ C where
  obj := x
  map := r.act
  map_id := r.ident
  map_comp := r.run

structure Twins (s : Scores C T V) (post : J → V) where
  west (t) : Act (fun p => s.X t (post p))
  east (t) : Act (fun p => s.Y t (post p))
  play (t) {p q} (f : p ⟶ q) :
    s.plays t ((west t).act f) ((east t).act f)

variable [Abel C] {s : Scores C T V} {post : J → V}

section

variable {n : ℕ} (j : Cube.Vtx n ⥤ J) (v : Cube.Vtx n) (p : J)

def exitRow (e : ∀ w, Cube.Edge v w → j.obj w = p)
    (w : {w // Cube.Edge v w}) : j.obj v ⟶ p :=
  j.map (Cube.hom w.property.le) ≫ eqToHom (e w.val w.property)

def entryRow (e : ∀ w, Cube.Edge w v → j.obj w = p)
    (w : {w // Cube.Edge w v}) : p ⟶ j.obj v :=
  eqToHom (e w.val w.property).symm ≫ j.map (Cube.hom w.property.le)

private theorem exit_monic (e : ∀ w, Cube.Edge v w → j.obj w = p)
    (none : ∀ w, ¬ Cube.Edge w v)
    (x : J ⥤ C) (h : Stepped (j ⋙ x)) :
    (bipro.lift fun w => x.map (exitRow j v p e w)).Monic := by
  let f := bipro.lift fun w => x.map (exitRow j v p e w)
  let r := f.ker.incl
  apply f.exact_ker.monic_iff.mpr
  change r = 0
  rw [← Mor.seq_aid r]
  apply h v _ _ _ (fun w a => (none w a).elim)
  intro w a
  have k : r ≫ₐ x.map (exitRow j v p e ⟨w,a⟩) = 0 :=
    calc
      _ = r ≫ₐ f ≫ₐ bipro.proj _ ⟨w,a⟩ := by rw [bipro.lift_proj]
      _ = 0 := by rw [← Mor.seq_assoc,f.exact_ker.seq_eq_zero,Mor.zero_seq]
  change r ≫ x.map (_ ≫ eqToHom (e w a)) = 0 at k
  have ep := e w a
  subst p
  simpa using! k

private theorem entry_epic (e : ∀ w, Cube.Edge w v → j.obj w = p)
    (none : ∀ w, ¬ Cube.Edge v w)
    (x : J ⥤ C) (h : Stepped (j ⋙ x)) :
    (bipro.desc fun w => x.map (entryRow j v p e w)).Epic := by
  let f := bipro.desc fun w => x.map (entryRow j v p e w)
  let r := f.range.proj
  apply f.exact_range.epic_iff.mpr
  change r = 0
  rw [← Mor.aid_seq r]
  apply h v _ _ (fun w a => (none w a).elim)
  intro w a
  have k : x.map (entryRow j v p e ⟨w,a⟩) ≫ₐ r = 0 :=
    calc
      _ = (bipro.incl _ ⟨w,a⟩ ≫ₐ f) ≫ₐ r := by rw [bipro.incl_desc]
      _ = 0 := by rw [Mor.seq_assoc,f.exact_range.seq_eq_zero,Mor.seq_zero]
  change x.map (eqToHom (e w a).symm ≫ _) ≫ r = 0 at k
  have ep := e w a
  subst p
  simpa using! k

def Twins.Both (a : Twins s post) :=
  ∀ t, Stepped (j ⋙ (a.west t).text) ∧ Stepped (j ⋙ (a.east t).text)

theorem Twins.rise (e : ∀ w, Cube.Edge v w → j.obj w = p)
    (none : ∀ w, ¬ Cube.Edge w v)
    {a : Twins s post} (h : a.Both j) : s.Up (post (j.obj v)) (post p) :=
  ⟨_, inferInstance, fun t =>
    ⟨_, _, fun w => a.play t (exitRow j v p e w),
      exit_monic j v p e none _ (h t).1, exit_monic j v p e none _ (h t).2⟩⟩

theorem Twins.set (e : ∀ w, Cube.Edge w v → j.obj w = p)
    (none : ∀ w, ¬ Cube.Edge v w)
    {a : Twins s post} (h : a.Both j) : s.Onto (post p) (post (j.obj v)) :=
  ⟨_, inferInstance, fun t =>
    ⟨_, _, fun w => a.play t (entryRow j v p e w),
      entry_epic j v p e none _ (h t).1, entry_epic j v p e none _ (h t).2⟩⟩

end

section

open Probe (koszul axis bundle)

private theorem koszul_obj (p i) {h : ℚ} (hh : 0 ≤ h) (j) :
    (koszul d p i hh).obj j = bundle d (p + Cube.level j • axis i h) := by
  suffices e : ∑ k, Probe.Koszul.weight d i h j k = Cube.level j • h by
    change bundle _ (p + axis i (∑ k, Probe.Koszul.weight d i h j k)) = _
    rw [e,map_nsmul]
  unfold Cube.level
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  unfold Probe.Koszul.weight
  split <;> simp

variable {post : Pad u → V}

def Twins.Echo (a : Twins s post) :=
  ∀ t, Responds (a.west t).text ∧ Responds (a.east t).text

omit [SmallCategory S] in
private theorem seat_eq (e : S) {p q : Probe.Line ℚ d} {x y} (h : p = q) :
    (⟨e,p,x⟩ : Pad u) = ⟨e,q,y⟩ := by cases h; rfl

theorem Twins.step {a : Twins s post} (echo : a.Echo) (e : S)
    (f : ℚ → ι → ℚ) (high : ∀ p, ∀ᶠ k in atTop, u e (bundle d (p + f k)))
    (p i) {h : ℚ} (hh : 0 ≤ h) :
    ∀ᶠ k in atTop, ∀ x y,
      let l := post ⟨e,bundle d (p + f k),x⟩
      let r := post ⟨e,bundle d (p + axis i h + f k),y⟩
      s.Up l r ∧ s.Onto l r := by
  have seats (q) : ∀ᶠ k in atTop, ∃ j : Cube.Vtx (d i + 1) ⥤ Pad u,
      a.Both j ∧ ∀ v r y, q + Cube.level v • axis i h = r →
        j.obj v = ⟨e,bundle d (r + f k),y⟩ := by
    filter_upwards [eventually_all.mpr (fun v : Cube.Vtx (d i + 1) =>
      high (q + Cube.level v • axis i h))] with k hu
    have ok (v) : u e ((koszul d (q + f k) i hh).obj v) := by
      rw [koszul_obj, add_right_comm]
      exact hu v
    refine ⟨FullDom.lift _ ok ⋙ Pad.row u e,
      fun t => ⟨(echo t).1 e _ i hh ok, (echo t).2 e _ i hh ok⟩,?_⟩
    intro v r y eq
    change (⟨e,(koszul ..).obj v,ok v⟩ : Pad u) = _
    apply seat_eq
    rw [koszul_obj,add_right_comm,eq]
  filter_upwards [seats p, seats (p - d i • axis i h)] with k up onto x y
  dsimp only
  constructor
  · obtain ⟨j,g,m⟩ := up
    let v : Cube.Vtx (d i + 1) := fun _ => false
    have z : Cube.level v = 0 := by simp [Cube.level,v]
    rw [← m v p x (by simp [z])]
    apply Twins.rise j v _ _ _ g
    · intro w b; apply m; simp [b.level,z]
    · intro w b; have := b.level; omega
  · obtain ⟨j,g,m⟩ := onto
    let v : Cube.Vtx (d i + 1) := fun _ => true
    have z : Cube.level v = d i + 1 := by simp [Cube.level,v]
    rw [← m v _ y (by rw [z,succ_nsmul,← add_assoc,sub_add_cancel])]
    apply Twins.set j v _ _ _ g
    · intro w b
      apply m
      have := b.level
      rw [show Cube.level w = d i by omega,sub_add_cancel]
    · intro w b; have := b.level; have := Cube.level_add_codim w; omega

end

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
