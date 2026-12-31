module

public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import Mathlib.Algebra.Group.Subgroup.Defs
public import OAI.NumberTheory.Langlands.ProtoSaturation

/-!
# Integral arrows on symbols as an additive category

When saturated, we will use this category as input to regular exact completion,
with covers the strict epimorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ProtoAdd

open scoped Ac
open bip

variable {G : Ac} [Abel G] (P : ProtoAdd G)

def hom {X Y : G} (x : P.Sym X) (y : P.Sym Y) : AddSubgroup (Mor X Y) where
  carrier := {f | P.Intg x y f}
  zero_mem' := P.intg_zero x y
  add_mem' := Intg.add
  neg_mem' := Intg.neg

/-- Category of symbols and integral maps. -/
@[instance_reducible]
def B : Ac where
  Carrier := Σ X, P.Sym X
  Hom x y := P.hom x.2 y.2
  id x := ⟨_, P.intg_aid x.2⟩
  seq f g := ⟨f.val ≫ₐ g.val, Intg.seq f.property g.property⟩
  id_seq f := Subtype.ext (Mor.aid_seq f.val)
  seq_id f := Subtype.ext (Mor.seq_aid f.val)
  seq_assoc f g h := Subtype.ext (Mor.seq_assoc f.val g.val h.val)
  add_seq f f' g := Subtype.ext (Mor.add_seq f.val f'.val g.val)
  seq_add f g g' := Subtype.ext (Mor.seq_add f.val g.val g'.val)
  zero := ⟨0, P.nil⟩
  id_zero := Subtype.ext (Mor.aid_zero G)
  plus x y := ⟨_, P.plus x.2 y.2⟩
  fst := ⟨_, P.intg_fst ..⟩
  snd := ⟨_, P.intg_snd ..⟩
  inl := ⟨_, P.intg_inl ..⟩
  inr := ⟨_, P.intg_inr ..⟩
  inl_fst x y := Subtype.ext (bip.inl_fst x.1 y.1)
  inl_snd x y := Subtype.ext (bip.inl_snd x.1 y.1)
  inr_fst x y := Subtype.ext (bip.inr_fst x.1 y.1)
  inr_snd x y := Subtype.ext (bip.inr_snd x.1 y.1)
  total x y := Subtype.ext (bip.total x.1 y.1)

@[instance_reducible]
def gen : AF P.B G where
  obj x := x.1
  map f := f.val
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem faithful : P.gen.Faithful :=
  fun _ _ _ _ => Subtype.ext

@[instance_reducible]
def sym (x : P.B) : P.Sym (P.gen x) := x.2

def weight (x : P.B) : ℝ := P.deg (P.sym x)

@[simp] theorem coe_weight (x : P.B) : (P.weight x : EReal) = P.d (P.sym x) ⊤ :=
  P.coe_deg _

@[instance_reducible]
def obj {X : G} (x : P.Sym X) : P.B := ⟨_, x⟩

variable {x y z : P.B}

theorem ext {f g : Mor x y} (h : P.gen.map f = P.gen.map g) : f = g :=
  P.faithful h

theorem intg (f : Mor x y) : P.Intg (P.sym x) (P.sym y) (P.gen.map f) :=
  f.property

theorem respects (e : IsoA x y) : P.Respects (P.sym x) (P.sym y) (P.gen.iso e) :=
  ⟨P.intg _, P.intg _⟩

theorem weight_iso (e : IsoA x y) : P.weight x = P.weight y := by
  rw [← EReal.coe_eq_coe_iff, coe_weight, coe_weight, (P.respects e).total]

@[instance_reducible]
def arrow {f : Mor (P.gen x) (P.gen y)} (hf : P.Intg (P.sym x) (P.sym y) f) :
    Mor x y := ⟨f, hf⟩

@[simp] theorem gen_arrow {f : Mor (P.gen x) (P.gen y)} (hf) :
    P.gen.map (P.arrow (f := f) hf) = f := rfl

@[instance_reducible]
def iso {e : IsoA (P.gen x) (P.gen y)} (he : P.Respects (P.sym x) (P.sym y) e) :
    IsoA x y :=
  ⟨P.arrow he.1, P.arrow he.2, P.ext e.hom_inv, P.ext e.inv_hom⟩

structure SM (f : Mor x y) : Prop where
  monic : (P.gen.map f).Monic
  strict : P.Strict (P.sym x) (P.sym y) (P.gen.map f)

structure SE (f : Mor x y) : Prop where
  epic : (P.gen.map f).Epic
  strict : P.Strict (P.sym x) (P.sym y) (P.gen.map f)

theorem sm_iso (e : IsoA x y) : P.SM e.hom :=
  ⟨(P.gen.iso e).hom_monic, (P.respects e).strict⟩

theorem se_iso (e : IsoA x y) : P.SE e.hom :=
  ⟨(P.gen.iso e).hom_epic, (P.respects e).strict⟩

theorem sm_aid (x : P.B) : P.SM (aid x) := P.sm_iso (.refl x)
theorem se_aid (x : P.B) : P.SE (aid x) := P.se_iso (.refl x)

/-- Strict short exact sequence. -/
structure SES (i : Mor x y) (p : Mor y z) : Prop where
  sm : P.SM i
  se : P.SE p
  exact : ExactA (P.gen.map i) (P.gen.map p)

theorem range_sm (f : Mor x y) (hf : (P.gen.map f).Monic)
    (h : P.d (P.sym y) (P.gen.map f).range ≤ P.weight x) :
    P.SM f := by
  rw [coe_weight] at h
  refine ⟨hf, P.intg f, le_antisymm (P.intg f).total ?_⟩
  rwa [hf.ker, P.d_bot, add_zero]

theorem se_of_le (f : Mor x y) (hf : (P.gen.map f).Epic)
    (h : (P.weight y : EReal) + P.d (P.sym x) (P.gen.map f).ker ≤ P.weight x) :
    P.SE f := by
  rw [coe_weight, coe_weight] at h
  refine ⟨hf, P.intg f, le_antisymm (P.intg f).total ?_⟩
  rwa [hf.range]

theorem weight_le (f : Mor x y) (he : (P.gen.map f).IsIso) :
    P.weight x ≤ P.weight y := by
  rw [← EReal.coe_le_coe_iff, coe_weight, coe_weight, ← he.epic.range]
  exact (P.intg f).total_le_range he.monic

theorem isIso (f : Mor x y) (he : (P.gen.map f).IsIso)
    (h : P.Strict (P.sym x) (P.sym y) (P.gen.map f)) : f.IsIso :=
  (P.iso (e := he.iso) h.respects).hom_isIso

theorem isIso_of_le (f : Mor x y) (he : (P.gen.map f).IsIso)
    (h : P.weight y ≤ P.weight x) : f.IsIso := by
  apply P.isIso f he
  refine (P.range_sm f he.monic ?_).strict
  rwa [he.epic.range, ← coe_weight, EReal.coe_le_coe_iff]

variable {P} {f : Mor x y} {g : Mor y z}

namespace SM

theorem seq (h : P.SM f) (k : P.SM g) : P.SM (f ≫ₐ g) :=
  ⟨h.monic.seq k.monic, h.strict.seq_mono k.strict k.monic⟩

theorem pull_weight (h : P.SM f) (V : Sb (P.gen y)) (hv : V ≤ (P.gen.map f).range) :
    P.d (P.sym x) ((P.gen.map f).pull V) = P.d (P.sym y) V := by
  rw [h.strict.pull hv, h.monic.ker, d_bot, add_zero]

theorem range (h : P.SM f) :
    P.d (P.sym y) (P.gen.map f).range = P.weight x := by
  rw [← Mor.push_top, h.strict.push_all h.monic, coe_weight]

theorem lift (h : P.SM f) (p : Mor z y)
    (hp : (P.gen.map p).range ≤ (P.gen.map f).range) : ∃ i, i ≫ₐ f = p := by
  obtain ⟨i, hi⟩ := h.monic.exists_lift _ hp
  have e : P.Intg (P.sym z) (P.sym x) i :=
    h.strict.lift h.monic (by rw [hi]; exact P.intg _)
  exact ⟨P.arrow e, P.ext hi⟩

end SM

namespace SE

theorem seq (h : P.SE f) (k : P.SE g) : P.SE (f ≫ₐ g) :=
  ⟨h.epic.seq k.epic, h.strict.seq_epi k.strict h.epic⟩

theorem total (h : P.SE f) :
    (P.weight x : EReal) = P.weight y + P.d (P.sym x) (P.gen.map f).ker := by
  rw [coe_weight, h.strict.total, h.epic.range, coe_weight]

theorem desc (h : P.SE f) (p : Mor x z)
    (hp : (P.gen.map f).ker ≤ (P.gen.map p).ker) : ∃ i, f ≫ₐ i = p := by
  obtain ⟨i, hi⟩ := h.epic.exists_desc _ hp
  have e : P.Intg (P.sym y) (P.sym z) i :=
    h.strict.desc h.epic (by rw [hi]; exact P.intg _)
  exact ⟨P.arrow e, P.ext hi⟩

end SE

namespace SES

theorem weight (h : P.SES f g) : P.weight y = P.weight x + P.weight z := by
  rw [← EReal.coe_eq_coe_iff, h.se.total, ← h.exact.range, h.sm.range, EReal.coe_add,
    add_comm]

theorem short (h : P.SES f g) : ShortExactA (P.gen.map f) (P.gen.map g) :=
  ⟨h.sm.monic, h.exact, h.se.epic⟩

theorem zero (h : P.SES f g) : f ≫ₐ g = 0 :=
  P.ext h.exact.seq_eq_zero

end SES

namespace Saturated
variable (h : P.Saturated)
include h

theorem sub (x : P.B) (U : Sb (P.gen x)) (hu : P.d (P.sym x) U ≠ ⊥) :
    ∃ (z : P.B) (i : Mor z x), P.SM i ∧ (P.gen.map i).range = U := by
  obtain ⟨a, ha⟩ := h (P.sym x) (Sq.mono U.incl U.incl_monic)
    (by simp) (by simpa)
  have he := (P.sat_mono _ _ _).mp ha
  exact ⟨P.obj a, P.arrow he.intg, ⟨U.incl_monic, he⟩, U.range_incl⟩

theorem quotient (x : P.B) (U : Sb (P.gen x)) (hu : P.d (P.sym x) U ≠ ⊥) :
    ∃ (z : P.B) (p : Mor x z), P.SE p ∧ (P.gen.map p).ker = U := by
  obtain ⟨a, ha⟩ := h (P.sym x) (Sq.epi U.proj U.proj_epic)
    (by simpa) (by simpa using P.d_top_ne_bot _)
  have he := (P.sat_epi _ _ _).mp ha
  exact ⟨P.obj a, P.arrow he.intg, ⟨U.proj_epic, he⟩, U.ker_proj⟩

theorem kernel (f : Mor x y) :
    ∃ (z : P.B) (i : Mor z x), P.SM i ∧ ExactA (P.gen.map i) (P.gen.map f) := by
  obtain ⟨z, i, k, e⟩ := h.sub x _ (P.intg f).endpoints.2
  exact ⟨z, i, k, ExactA.iff_range.mpr e⟩

theorem cokernel (f : Mor x y) :
    ∃ (z : P.B) (p : Mor y z), P.SE p ∧ ExactA (P.gen.map f) (P.gen.map p) := by
  obtain ⟨z, p, k, e⟩ := h.quotient y _ (P.intg f).endpoints.1
  exact ⟨z, p, k, ExactA.iff_range.mpr e.symm⟩

theorem factor (f : Mor x y) :
    ∃ (z : P.B) (p : Mor x z) (j : Mor z y),
      P.SE p ∧ (P.gen.map j).Monic ∧ p ≫ₐ j = f := by
  obtain ⟨z, p, k, e⟩ := h.quotient x _ (P.intg f).endpoints.2
  obtain ⟨j, hj⟩ := k.desc f e.le
  refine ⟨z, p, j, k, ?_, hj⟩
  rw [Mor.monic_iff_ker, ← k.epic.pull_injective.eq_iff, ← Mor.ker_seq, ← AF.map_seq,
    hj, Mor.pull_bot, e]

theorem gen_monic (f : Mor x y)
    (u : ∀ {z} (g : Mor z x), g ≫ₐ f = 0 → g = 0) :
    (P.gen.map f).Monic := by
  obtain ⟨z, i, -, e⟩ := h.kernel f
  rw [Mor.monic_iff_ker, ← e.range, u i (P.ext e.seq_eq_zero), AF.map_zero, Mor.range_zero]

/-- Restrict an epimorphism across a subobject. -/
theorem base_sm (k : P.SE f) {j : Mor z y} (l : P.SM j) :
    ∃ (w : P.B) (i : Mor w x) (p : Mor w z), P.SM i ∧ P.SE p ∧
      i ≫ₐ f = p ≫ₐ j ∧
      (P.gen.map i).range = (P.gen.map f).pull (P.gen.map j).range := by
  have d := k.strict.pull_all k.epic (P.gen.map j).range
  rw [l.range] at d
  obtain ⟨w, i, hi, he⟩ := h.sub x ((P.gen.map f).pull (P.gen.map j).range)
    (by rw [d]; exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, (P.intg f).endpoints.2⟩)
  have he' : (P.gen.map (i ≫ₐ f)).range = (P.gen.map j).range := by
    rw [AF.map_seq, Mor.range_seq, he, k.epic.push_pull]
  obtain ⟨p, hp⟩ := l.lift (i ≫ₐ f) he'.le
  refine ⟨w, i, p, hi, P.se_of_le p ?_ ?_, hp.symm, he⟩
  · rw [Mor.epic_iff_range, ← l.monic.push_injective.eq_iff, ← Mor.range_seq, Mor.push_top,
      ← AF.map_seq, hp, he']
  · have hk : (P.gen.map p).ker = (P.gen.map i).pull (P.gen.map f).ker := by
      rw [← Mor.ker_seq, ← AF.map_seq, ← hp, AF.map_seq, Mor.ker_seq, l.monic.ker,
        Mor.pull_bot]
    rw [hk, hi.pull_weight _ (by rw [he]; exact Mor.ker_le_pull ..),
      ← d, ← he, hi.range]

end Saturated

theorem sm_graph (P : ProtoAdd G) {x y : P.B} (g : Mor x y) :
    P.SM (lift (aid x) g) := by
  apply P.range_sm _ (monic_graph (P.gen.map g))
  change P.d (P.plus (P.sym x) (P.sym y)) (lift (aid _) (P.gen.map g)).range ≤ _
  rw [range_graph, (P.intg g).graph, coe_weight]

theorem SE.map {w : P.B} {i : Mor z w} (h : P.SE f) (k : P.SE i) :
    P.SE (map f i) :=
  ⟨epic_map h.epic k.epic, h.strict.map k.strict⟩

theorem Saturated.base (h : P.Saturated) (k : P.SE f) (j : Mor z y) :
    ∃ (w : P.B) (i : Mor w x) (p : Mor w z), P.SE p ∧ i ≫ₐ f = p ≫ₐ j := by
  obtain ⟨w, i, p, -, hp, he, -⟩ := h.base_sm ((P.se_aid z).map k) (P.sm_graph j)
  exact ⟨w, i ≫ₐ snd, p, hp,
    by simpa using congrArg (fun t => t ≫ₐ snd) he⟩

instance [QLinear G] : QLinear P.B where
  isIso_nsmul_aid x n hn := by
    refine P.isIso_of_le _ ?_ le_rfl
    change ((P.gen.mapHom x x) (n • aid x)).IsIso
    rw [map_nsmul]
    exact QLinear.isIso_nsmul_aid _ _ hn

end OAI.NumberTheory.Langlands.ProtoAdd
