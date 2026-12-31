module

public import OAI.NumberTheory.Langlands.Layer

/-!
# Bounded maps

A function between tubes is bounded if induced by a single map
of formal bundles, up to scalar shift. Such maps
* induce maps between layers under appropriate inclusions,
* preserve base lattices precisely when they come from actual morphisms.

A bounded isomorphism identifies the posets of bounded lattices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open BL

variable {C : Ac} [Abel C] [Tau C] {B D E : FB C}
variable {L M : BL B} {P Q : BL D}

namespace Tube

theorem exists_move_mem_base (x : Tube B) : ∃ t, Tube.move t x ∈ base B := by
  obtain ⟨d, hd, y, e⟩ := Pole.exists_ge 0 (eval 0 x)
  refine ⟨-d, ?_⟩
  rw [mem_base, ← map_tau hd, eval_map, ← e]
  exact Pole.lower_same _

theorem map_injective : Function.Injective (map (B := B) (D := D)) := by
  intro u v huv
  refine FB.ext fun t => Mor.ext fun y => ?_
  obtain ⟨x, hx, rfl⟩ := exists_residue y
  rw [map_residue u _ hx, map_residue v _ hx, huv]

def Bounded (f : Tube B → Tube D) : Prop :=
  ∃ (s : ℝ) (u : Mor B D), ∀ x, f x = Tube.move s (map u x)

theorem bounded_map (u : Mor B D) : Bounded (map u) :=
  ⟨0, u, fun _ => (move_zero _).symm⟩

theorem bounded_move (B : FB C) (s : ℝ) : Bounded (Tube.move (B := B) s) :=
  ⟨s, aid _, fun _ => by rw [map_aid]⟩

theorem bounded_id (B : FB C) : Bounded (@id (Tube B)) :=
  ⟨0, aid _, by simp⟩

namespace Bounded

variable {f : Tube B → Tube D}

theorem comp {g : Tube D → Tube E} (hg : Bounded g) (hf : Bounded f) : Bounded (g ∘ f) := by
  obtain ⟨s, u, h⟩ := hf
  obtain ⟨t, v, k⟩ := hg
  exact ⟨t+s, u ≫ₐ v, fun x => by simp [k, h, map_move]⟩

theorem move (hf : Bounded f) (t : ℝ) (x : Tube B) :
    f (Tube.move t x) = Tube.move t (f x) := by
  obtain ⟨s, u, h⟩ := hf
  rw [h, h, map_move, move_move, move_move, add_comm]

theorem sub (hf : Bounded f) (x y : Tube B) : f (x-y) = f x - f y := by
  obtain ⟨s, u, h⟩ := hf
  simp [h]

theorem sends_move (hf : Bounded f) (h : ∀ x ∈ L, f x ∈ P) (t : ℝ) :
    ∀ x ∈ L.move t, f x ∈ P.move t :=
  fun x hx => mem_move.mpr (by rw [← hf.move]; exact h _ hx)

end Bounded
end Tube

namespace BL

variable {f : Tube B → Tube D}

theorem Regular.comp_bounded {Y : C} {g : Tube D → El Y}
    (hg : P.Regular g) (hf : Tube.Bounded f) (h : ∀ x ∈ L, f x ∈ P) :
    L.Regular (g ∘ f) := by
  obtain ⟨t, hg'⟩ := hg
  obtain ⟨s, u, hu⟩ := hf
  refine ⟨t+s, ?_⟩
  intro X p hp hp'
  obtain ⟨v, hv⟩ := hg' (hp.map u) fun a => by
    obtain ⟨x, hx, e⟩ := hp' a
    exact ⟨f x, h x hx, by simp [hu, e]⟩
  exact ⟨v, fun a x hx e => hv a _ (h x hx) (by simp [hu, e])⟩

namespace Layer

variable (R : Layer L M) (S : Layer P Q)
  (hf : Tube.Bounded f) (h : ∀ x ∈ L, f x ∈ P)
  (k : ∀ x ∈ L, x ∈ M → f x ∈ Q)
include hf h k

theorem exists_map : ∃ u : Mor R.obj S.obj, ∀ x ∈ L, u (R.cl x) = S.cl (f x) :=
  R.exists_desc (S.regular.comp_bounded hf h) fun x hx hx' =>
    (S.ker (h x hx)).mpr (k x hx hx')

def map : Mor R.obj S.obj :=
  (R.exists_map S hf h k).choose

theorem map_cl (x) (hx : x ∈ L) : R.map S hf h k (R.cl x) = S.cl (f x) :=
  (R.exists_map S hf h k).choose_spec x hx

end Layer
end BL

namespace Tube

theorem Bounded.integral {f : Tube B → Tube D} (hf : Bounded f)
    (h : ∀ x ∈ base B, f x ∈ base D) : ∃ u : Mor B D, ∀ x, map u x = f x := by
  have : ∀ t, ∃ v : Mor (win t B) (win t D),
      ∀ x ∈ base B, v (residue t x) = residue t (f x) :=
    fun t => (baseLayer B t).exists_map (baseLayer D t) hf h
      (fun x _ hx => hf.sends_move h (-t) x hx)
  choose v hv using this
  let u : Mor B D := FB.mkMor v (by
    intro s t hst
    refine Mor.ext fun y => ?_
    obtain ⟨x, hx, rfl⟩ := exists_residue y
    rw [Mor.seq_apply, Mor.seq_apply, hv t x hx, down_residue hst hx, hv s x hx,
      down_residue hst (h x hx)])
  have eq : ∀ x ∈ base B, map u x = f x := by
    intro x hx
    ext t
    rw [← incl_residue _ (map_base u hx), ← incl_residue _ (h x hx),
      ← map_residue u t hx]
    exact congrArg _ (hv t x hx)
  refine ⟨u, fun x => ?_⟩
  obtain ⟨t, ht⟩ := exists_move_mem_base x
  apply move_injective t
  rw [← map_move, eq _ ht, hf.move]

theorem Bounded.image_mod {f : Tube B → Tube D} (hf : Bounded f)
    (L : BL B) (t : ℝ) :
    IsPiece (fun y => ∃ x ∈ L, eval t (f x) = y) := by
  obtain ⟨s, u, h⟩ := hf
  refine ((L.read (t+s)).push u).isPiece.congr fun _ => ?_
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp [h]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by simp [h]⟩

theorem Bounded.continuous {f : Tube B → Tube D} (hf : Bounded f)
    (P : BL D) : ∃ t, ∀ x, eval t x = 0 → f x ∈ P := by
  obtain ⟨s, u, h⟩ := hf
  obtain ⟨t, Q, rfl⟩ := P.exists_load
  exact ⟨t+s, fun x hx => by simp [h, hx]⟩

/-- Bounded isomorphism. -/
structure Iso (B D : FB C) extends Tube B ≃ Tube D where
  bounded : Bounded toFun
  invBounded : Bounded invFun

namespace Iso

def hom (e : Iso B D) := e.toFun

instance : CoeFun (Iso B D) (fun _ => Tube B → Tube D) := ⟨hom⟩

def symm (e : Iso B D) : Iso D B where
  toEquiv := e.toEquiv.symm
  bounded := e.invBounded
  invBounded := e.bounded

def trans (e : Iso B D) (g : Iso D E) : Iso B E where
  toEquiv := e.toEquiv.trans g.toEquiv
  bounded := g.bounded.comp e.bounded
  invBounded := e.invBounded.comp g.invBounded

variable (e : Iso B D)

@[simp] theorem symm_apply (x) : e.symm (e x) = x := e.left_inv x
@[simp] theorem apply_symm (x) : e (e.symm x) = x := e.right_inv x
@[simp] theorem symm_symm : e.symm.symm = e := rfl
theorem move (t : ℝ) (x) : e (Tube.move t x) = Tube.move t (e x) :=
  e.bounded.move t x
theorem sub (x y) : e (x-y) = e x - e y := e.bounded.sub x y

def push (L : BL B) : BL D where
  has y := e.symm y ∈ L
  isBL := by
    have hb : Bounded e.symm := e.invBounded
    obtain ⟨t, h⟩ := hb.continuous L
    have hf : Bounded e := e.bounded
    refine ⟨t, ⟨_, hf.image_mod L t⟩, fun y => ⟨fun hy => ⟨_, hy, by simp⟩, ?_⟩⟩
    rintro ⟨x, hx, k⟩
    have hd := h (y - e x) (by simp [k])
    rw [sub, symm_apply] at hd
    simpa using L.add_mem hd hx

def lattice : BL B ≃o BL D where
  toFun := e.push
  invFun := e.symm.push
  left_inv L := BL.ext fun x => by
    change e.symm (e x) ∈ L ↔ _
    simp
  right_inv P := BL.ext fun y => by
    change e (e.symm y) ∈ P ↔ _
    simp
  map_rel_iff' {L M} := by
    constructor
    · intro h x hx
      have : e.symm (e x) ∈ M :=
        h (show e x ∈ e.push L from show e.symm (e x) ∈ L by simpa)
      simpa
    · exact fun h _ hx => h hx

theorem mem_lattice (y) : y ∈ e.lattice L ↔ e.symm y ∈ L := Iff.rfl
@[simp] theorem apply_mem_lattice (x) : e x ∈ e.lattice L ↔ x ∈ L := by
  rw [mem_lattice, symm_apply]

@[simp] theorem lattice_move (L) (t : ℝ) :
    e.lattice (BL.move L t) = (e.lattice L).move t :=
  BL.ext fun _ => by simp only [mem_move, mem_lattice, move]

/-- Isomorphism obtained from two maps with composites scalar. -/
def ofMutual (u : Mor B D) (v : Mor D B) {s t : ℝ} (h : 0 ≤ s+t)
    (h₁ : u ≫ₐ v = tau (s+t) B) (h₂ : v ≫ₐ u = tau (s+t) D) : Iso B D where
  toFun x := Tube.move s (map u x)
  invFun x := Tube.move t (map v x)
  left_inv x := by
    dsimp only
    rw [map_move, ← map_seq, h₁, map_tau h, move_move, add_comm t s, move_move]
    simp
  right_inv x := by
    dsimp only
    rw [map_move, ← map_seq, h₂, map_tau h, move_move]
    simp
  bounded := ⟨_, u, fun _ => rfl⟩
  invBounded := ⟨_, v, fun _ => rfl⟩

end Iso
end Tube
end OAI.NumberTheory.Langlands
