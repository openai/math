module

public import OAI.NumberTheory.Langlands.BL
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Layers of bounded lattices

A layer of bounded lattices is an object in the abelian category,
characterized by a universal property on elements. We also prove this property
for the windows of the base lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {B : FB C} {X Y : C}

open Pole in
theorem Pole.Plot.factor {p : El X → Pole B} {q : El Y → Pole B}
    (hp : Plot p) (hq : Plot q) (iq : Function.Injective q)
    (h : ∀ x, ∃ y, q y = p x) : ∃ f : Mor X Y, ∀ x, q (f x) = p x := by
  obtain ⟨a, u, v, hu, hv⟩ := hp.exists_pair hq
  have hv' : v.Monic := fun _ _ e => iq (by rw [hv, hv, e])
  have hr : u.range ≤ v.range := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, e⟩ := h x
    rw [hv, hu] at e
    exact ⟨y, incl_injective _ _ e⟩
  obtain ⟨f, hf⟩ := hv'.exists_lift u hr
  exact ⟨f, fun x => by rw [hv, hu, ← Mor.seq_apply, hf]⟩

theorem Piece.exists_injective (S : Piece B) :
    ∃ (X : C) (p : El X → Pole B), Pole.Plot p ∧ Function.Injective p ∧
      ∀ x, x ∈ S ↔ ∃ y, p y = x := by
  obtain ⟨a, h⟩ := S.exists_le_cap
  let T := S.atWin a
  refine ⟨_, _, (Pole.plot_incl B a).comp T.incl,
    fun _ _ e => T.incl_monic (Pole.incl_injective _ _ e), fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := (Pole.lower_eq_zero ..).mp (h hx)
    obtain ⟨z, rfl⟩ := Sb.mem_iff.mp (show y ∈ T from hx)
    exact ⟨z, rfl⟩
  · rintro ⟨y, rfl⟩
    exact T.incl_mem y

namespace BL

variable {L M : BL B} {g : Tube B → El Y} {s t : ℝ} {x y : Tube B}

/-- A regular map into an object, read through depth t. -/
def RegularAt (L : BL B) (t : ℝ) (g : Tube B → El Y) : Prop :=
  ∀ {X : C} {p : El X → Pole B}, Pole.Plot p → (∀ a, p a ∈ L.read t) →
    ∃ f : Mor X Y, ∀ a x, x ∈ L → Tube.eval t x = p a → g x = f a

theorem RegularAt.mono (h : s ≤ t) (hg : L.RegularAt s g) : L.RegularAt t g := by
  intro X p hp hp'
  obtain ⟨f, hf⟩ := hg (hp.lower (t-s)) fun a => by
    obtain ⟨x, hx, e⟩ := hp' a
    exact ⟨x, hx, by rw [← e, Tube.compat x h]⟩
  exact ⟨f, fun a x hx e => hf a x hx (by rw [← e, Tube.compat x h])⟩

def Regular (L : BL B) (g : Tube B → El Y) : Prop :=
  ∃ t, L.RegularAt t g

theorem Regular.add (hg : L.Regular g) (hx : x ∈ L) (hy : y ∈ L) :
    g (x + y) = g x + g y := by
  obtain ⟨t, h⟩ := hg
  obtain ⟨X, p, hp, e⟩ := (L.read t).exists_plot
  obtain ⟨f, hf⟩ := h hp fun a => (e _).mpr ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := (e _).mp ⟨x, hx, rfl⟩
  obtain ⟨b, hb⟩ := (e _).mp ⟨y, hy, rfl⟩
  rw [hf a x hx ha.symm, hf b y hy hb.symm, ← Mor.map_add]
  exact hf _ _ (L.add_mem hx hy) (by rw [map_add, hp.add, ha, hb])

theorem mem_move_nonpos (h : s ≤ 0) (hx : x ∈ L) : Tube.move s x ∈ L :=
  have : L.move s ≤ L := by simpa using move_mono (le_refl L) h
  this ((move_mem_move ..).mpr hx)

theorem Regular.tau (hg : L.Regular g) (hs : 0 ≤ s) (hx : x ∈ L) :
    g (Tube.move (-s) x) = tau s Y (g x) := by
  obtain ⟨t, h⟩ := hg
  obtain ⟨X, p, hp, e⟩ := (L.read t).exists_plot
  obtain ⟨f, hf⟩ := h hp fun a => (e _).mpr ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := (e _).mp ⟨x, hx, rfl⟩
  rw [hf a x hx ha.symm, ← Mor.seq_apply, ← tau_nat, Mor.seq_apply]
  apply hf _ _ (mem_move_nonpos (neg_nonpos.mpr hs) hx)
  rw [hp.tau, ha, ← Tube.map_tau hs]
  rfl

/-- Presentation for L modulo L ⊓ M. Values of `cl` off L unspecified. -/
structure Layer (L M : BL B) where
  obj : C
  cl : Tube B → El obj
  regular : L.Regular cl
  onto (y : El obj) : ∃ x ∈ L, cl x = y
  ker {x : Tube B} : x ∈ L → (cl x = 0 ↔ x ∈ M)

namespace Layer

variable (R : Layer L M)

@[simp] theorem zero : R.cl 0 = 0 := (R.ker L.zero_mem).mpr M.zero_mem
theorem add (hx : x ∈ L) (hy : y ∈ L) : R.cl (x+y) = R.cl x + R.cl y :=
  R.regular.add hx hy
theorem sub (hx : x ∈ L) (hy : y ∈ L) : R.cl (x-y) = R.cl x - R.cl y := by
  rw [eq_sub_iff_add_eq, ← add R (L.sub_mem hx hy) hy, sub_add_cancel]
theorem eq_iff (hx : x ∈ L) (hy : y ∈ L) : R.cl x = R.cl y ↔ x - y ∈ M := by
  rw [← sub_eq_zero, ← sub R hx hy, R.ker (L.sub_mem hx hy)]
theorem tau_cl (hs : 0 ≤ s) (hx : x ∈ L) :
    tau s R.obj (R.cl x) = R.cl (Tube.move (-s) x) :=
  (R.regular.tau hs hx).symm

theorem hom_ext {f g : Mor R.obj Y} (h : ∀ x ∈ L, f (R.cl x) = g (R.cl x)) : f = g :=
  Mor.ext fun y => let ⟨x, hx, e⟩ := R.onto y; e ▸ h x hx

theorem exists_desc (hg : L.Regular g) (hk : ∀ x ∈ L, x ∈ M → g x = 0) :
    ∃ f : Mor R.obj Y, ∀ x ∈ L, f (R.cl x) = g x := by
  obtain ⟨s, hr⟩ := R.regular
  obtain ⟨t, h⟩ := hg
  obtain ⟨X, p, hp, e⟩ := (L.read (max s t)).exists_plot
  obtain ⟨u, hu⟩ := hr.mono (le_max_left s t) hp (fun a => (e _).mpr ⟨a, rfl⟩)
  obtain ⟨v, hv⟩ := h.mono (le_max_right s t) hp (fun a => (e _).mpr ⟨a, rfl⟩)
  have epi : u.Epic := by
    intro y
    obtain ⟨x, hx, rfl⟩ := R.onto y
    obtain ⟨a, ha⟩ := (e _).mp ⟨x, hx, rfl⟩
    exact ⟨a, (hu a x hx ha.symm).symm⟩
  obtain ⟨f, hf⟩ := epi.exists_desc v fun a ha => by
    rw [Mor.mem_ker] at ha ⊢
    obtain ⟨x, hx, ex⟩ := (e _).mpr ⟨a, rfl⟩
    rw [← hu a x hx ex, R.ker hx] at ha
    rw [← hv a x hx ex, hk x hx ha]
  refine ⟨f, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := (e _).mp ⟨x, hx, rfl⟩
  rw [hu a x hx ha.symm, hv a x hx ha.symm, ← Mor.seq_apply, hf]

def ofPlot {p : El X → Pole B} (hp : Pole.Plot p) (ip : Function.Injective p)
    (e : ∀ z, z ∈ L.read t ↔ ∃ a, p a = z)
    (q : Mor X Y) (hq : q.Epic)
    (hk : ∀ x ∈ L, ∀ a, p a = Tube.eval t x → (q a = 0 ↔ x ∈ M)) :
    Layer L M where
  obj := Y
  cl x := q (Function.invFun p (Tube.eval t x))
  regular := by
    refine ⟨t, ?_⟩
    intro Z r hr hr'
    obtain ⟨u, hu⟩ := hr.factor hp ip (fun a => (e _).mp (hr' a))
    exact ⟨u ≫ₐ q, fun a x _ ex => by
      dsimp only
      rw [ex, ← hu, Function.leftInverse_invFun ip, Mor.seq_apply]⟩
  onto y := by
    obtain ⟨a, rfl⟩ := hq y
    obtain ⟨x, hx, ex⟩ := (e _).mpr ⟨a, rfl⟩
    exact ⟨x, hx, by rw [ex, Function.leftInverse_invFun ip]⟩
  ker {x} hx := by
    obtain ⟨a, ha⟩ := (e _).mp ⟨x, hx, rfl⟩
    rw [← ha, Function.leftInverse_invFun ip]
    exact hk x hx a ha

instance nonempty (L M : BL B) : Nonempty (Layer L M) := by
  obtain ⟨t, S, rfl⟩ := M.exists_load
  obtain ⟨X, p, hp, ip, e⟩ := (L.read t).exists_injective
  let K : Sb X := ⟨_, S.isSb_pull hp⟩
  refine ⟨ofPlot hp ip e K.proj K.proj_epic fun x _ a ha => ?_⟩
  rw [Sb.proj_eq_zero, mem_load, ← ha]
  rfl

end Layer

/-- Our default choice of layer. -/
def layer (L M : BL B) : Layer L M :=
  Classical.ofNonempty

theorem read_base (B : FB C) (t : ℝ) : (base B).read t = Piece.cap B t := by
  rcases le_total 0 t with ht|ht
  · have e : load t (Piece.cap B t) = base B := by rw [load_cap B t ht]; simp
    rw [← e, read_load]
  · ext x
    rw [Piece.mem_cap, Pole.lower_nonpos ht]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← Tube.compat y ht, mem_base.mp hy, map_zero]
    · rintro rfl; exact Piece.zero_mem _

/-- The base window realized as a layer. -/
def baseLayer (B : FB C) (t : ℝ) : Layer (base B) ((base B).move (-t)) :=
  Layer.ofPlot (Pole.plot_incl B t) (Pole.incl_injective B t)
    (t := t) (fun _ => by rw [read_base, Piece.mem_cap, Pole.lower_eq_zero])
    (aid _) (fun y => ⟨y, Mor.aid_apply _⟩)
    (fun x _ a ha => by
      rw [Mor.aid_apply, mem_move_base, neg_neg, ← ha,
        ← map_zero (Pole.incl B t), (Pole.incl_injective ..).eq_iff])

def residue (t : ℝ) (x : Tube B) : El (win t B) :=
  (baseLayer B t).cl x

theorem incl_residue (t : ℝ) (hx : x ∈ base B) :
    Pole.incl B t (residue t x) = Tube.eval t x := by
  have h : Tube.eval t x ∈ (base B).read t := ⟨x, hx, rfl⟩
  rw [read_base, Piece.mem_cap, Pole.lower_eq_zero] at h
  change Pole.incl B t ((aid (win t B)) (Function.invFun (Pole.incl B t) (Tube.eval t x))) = _
  rw [Mor.aid_apply, Function.invFun_eq h]

theorem exists_residue (y : El (win t B)) : ∃ x ∈ base B, residue t x = y :=
  (baseLayer B t).onto y

theorem down_residue (h : s ≤ t) (hx : x ∈ base B) :
    down B h (residue t x) = residue s x := by
  apply Pole.incl_injective
  rw [← Pole.lower_sub_incl, incl_residue _ hx, incl_residue _ hx, Tube.compat x h]

theorem map_base {D : FB C} (f : Mor B D) (hx : x ∈ base B) :
    Tube.map f x ∈ base D := by
  rw [mem_base] at hx ⊢
  simp [hx]

theorem map_residue {D : FB C} (f : Mor B D) (t : ℝ) (hx : x ∈ base B) :
    (win t).map f (residue t x) = residue t (Tube.map f x) := by
  apply Pole.incl_injective
  rw [← Pole.map_incl, incl_residue _ hx, incl_residue _ (map_base f hx), Tube.eval_map]

end BL
end OAI.NumberTheory.Langlands
