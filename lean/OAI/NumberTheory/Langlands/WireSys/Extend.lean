module

public import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.RankPP.RankLip
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Extension through attainment closure

The members of attainment closure are exactly cuts arbitrarily closely
approximated (relative error) after positive spectator. An embedding into
an attained target extends to attainment closure. This last property is
relative to either embedded image, so covers e.g. embeddings of subsystems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

variable {C : Ac} [Tensor C] {R S T : WireSys C} {X Z : C}

namespace Sample

/-- Apply direct image to a sample. -/
def push (f : Mor X Z) (a : S.Sample X) : S.Sample Z :=
  ⟨a.Y, a.pos, S.map (f ▷ₐ a.Y) a.p⟩

/-- Apply preimage to a sample. -/
def pull (f : Mor X Z) (a : S.Sample Z) : S.Sample X :=
  ⟨a.Y, a.pos, S.pre (f ▷ₐ a.Y) a.p⟩

/-- Cylinder a sample. -/
def cyl (Z : C) (a : S.Sample X) : S.Sample (X ⊗ₒ Z) :=
  ⟨a.Y, a.pos, S.map (tAssoc X Z a.Y).inv (S.ten.cyl13 Z a.p)⟩

theorem err_push (f : Mor X Z) (a : S.Sample X) (x : S.pred X) :
    (a.push f).err (S.map f x) ≤ a.err x := by
  dsimp only [err, push]
  rw [S.ten.cyl_map]
  exact div_le_div_of_nonneg_right (S.dist_map ..) a.pos.le

theorem err_pull (f : Mor X Z) (a : S.Sample Z) (x : S.pred Z) :
    (a.pull f).err (S.pre f x) ≤ a.err x := by
  dsimp only [err, pull]
  rw [S.ten.cyl_pre]
  exact div_le_div_of_nonneg_right (S.dist_pre ..) a.pos.le

theorem err_cyl (Z : C) (a : S.Sample X) (x : S.pred X) :
    (a.cyl Z).err (S.ten.cyl Z x) = a.err x * S.mass Z := by
  dsimp only [err, cyl]
  rw [← S.dist_map_hom (tAssoc X Z a.Y), PP.map_hom_inv]
  change dist (S.ten.cyl12 _ (S.ten.cyl Z x)) _ / _ = _
  rw [same_point x, S.dist_cyl13, mul_div_right_comm]

theorem err_join_add_err_meet (a b : S.Sample X) (x y : S.pred X) :
    (a.join b).err (x ⊔ y) + (a.meet b).err (x ⊓ y) ≤ a.err x + b.err y := by
  conv_rhs => rw [← append_err a b.pos, ← prepend_err b a.pos]
  dsimp only [err, join, meet, append, prepend]
  rw [← add_div, ← add_div, S.ten.cyl_inf, S.ten.cyl_sup]
  exact div_le_div_of_nonneg_right (dist_sup_add_dist_inf ..) (S.mass_nonneg _)

theorem Converges.push {a : ℕ → S.Sample X} {x} (h : Converges a x) (f : Mor X Z) :
    Converges (fun n => (a n).push f) (S.map f x) :=
  ⟨squeeze_zero (fun _ => err_nonneg ..) (fun _ => err_push ..) h.tendsto⟩

theorem Converges.pull {a : ℕ → S.Sample Z} {x} (h : Converges a x) (f : Mor X Z) :
    Converges (fun n => (a n).pull f) (S.pre f x) :=
  ⟨squeeze_zero (fun _ => err_nonneg ..) (fun _ => err_pull ..) h.tendsto⟩

variable {a b : ℕ → S.Sample X} {x y : S.pred X}

theorem Converges.cyl (ha : Converges a x) (Z : C) :
    Converges (fun n => (a n).cyl Z) (S.ten.cyl Z x) :=
  ⟨by simpa only [err_cyl, zero_mul] using ha.tendsto.mul_const (S.mass Z)⟩

theorem Converges.join (ha : Converges a x) (hb : Converges b y) :
    Converges (fun n => (a n).join (b n)) (x ⊔ y) :=
  ⟨squeeze_zero (fun _ => err_nonneg ..)
    (fun _ => (le_add_of_nonneg_right (err_nonneg ..)).trans (err_join_add_err_meet ..))
    (by simpa only [zero_add] using ha.tendsto.add hb.tendsto)⟩

theorem Converges.meet (ha : Converges a x) (hb : Converges b y) :
    Converges (fun n => (a n).meet (b n)) (x ⊓ y) :=
  ⟨squeeze_zero (fun _ => err_nonneg ..)
    (fun _ => (le_add_of_nonneg_left (err_nonneg ..)).trans (err_join_add_err_meet ..))
    (by simpa only [zero_add] using ha.tendsto.add hb.tendsto)⟩

variable (e : S.Emb T)

theorem map_push (f : Mor X Z) (a : S.Sample X) :
    (a.push f).map e = (a.map e).push f := by
  simp only [map, push, RawPP.Hom.app_map]

theorem map_pull (f : Mor X Z) (a : S.Sample Z) :
    (a.pull f).map e = (a.map e).pull f := by
  simp only [map, pull, RawPP.Hom.app_pre]

theorem map_cyl (Z : C) (a : S.Sample X) :
    (a.cyl Z).map e = (a.map e).cyl Z := by
  simp only [map, cyl, TensorPP.cyl13, TensorPP.cyl12, RawPP.Hom.app_map, Emb.app_cyl]

theorem map_join (a b : S.Sample X) : (a.join b).map e = (a.map e).join (b.map e) := by
  simp only [map, join, TensorPP.cyl13, TensorPP.cyl12, RawPP.Hom.app_sup, RawPP.Hom.app_map,
    Emb.app_cyl]
  rfl

theorem map_meet (a b : S.Sample X) : (a.meet b).map e = (a.map e).meet (b.map e) := by
  simp only [map, meet, TensorPP.cyl13, TensorPP.cyl12, RawPP.Hom.app_inf, RawPP.Hom.app_map,
    Emb.app_cyl]
  rfl

end Sample

open Sample

namespace Emb

/-- Simultaneous attainment from two embeddings. -/
def AttainRel (e : R.Emb S) (f : R.Emb T) (x : S.pred X) (y : T.pred X) : Prop :=
  ∃ a : ℕ → R.Sample X,
    Converges (fun n => (a n).map e) x ∧ Converges (fun n => (a n).map f) y

namespace AttainRel

variable {e : R.Emb S} {f : R.Emb T} {x x' : S.pred X} {y y' : T.pred X}

theorem base (e : R.Emb S) (f : R.Emb T) (x : R.pred X) : AttainRel e f (e x) (f x) := by
  have h : Converges (fun _ => bare x) x :=
    (converges_bare_iff _).mpr tendsto_const_nhds
  exact ⟨_, (converges_map ..).mpr h, (converges_map ..).mpr h⟩

theorem symm (h : AttainRel e f x y) : AttainRel f e y x := by
  obtain ⟨a, ha, ha'⟩ := h
  exact ⟨a, ha', ha⟩

theorem sup (h : AttainRel e f x y) (h' : AttainRel e f x' y') :
    AttainRel e f (x ⊔ x') (y ⊔ y') := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb, hb'⟩ := h'
  refine ⟨fun n => (a n).join (b n), ?_⟩
  simp only [map_join]
  exact ⟨ha.join hb, ha'.join hb'⟩

theorem inf (h : AttainRel e f x y) (h' : AttainRel e f x' y') :
    AttainRel e f (x ⊓ x') (y ⊓ y') := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb, hb'⟩ := h'
  refine ⟨fun n => (a n).meet (b n), ?_⟩
  simp only [map_meet]
  exact ⟨ha.meet hb, ha'.meet hb'⟩

theorem map (h : AttainRel e f x y) (g : Mor X Z) :
    AttainRel e f (S.map g x) (T.map g y) := by
  obtain ⟨a, h, h'⟩ := h
  refine ⟨fun n => (a n).push g, ?_⟩
  simp only [map_push]
  exact ⟨h.push g, h'.push g⟩

theorem pre (h : AttainRel e f x y) (g : Mor Z X) :
    AttainRel e f (S.pre g x) (T.pre g y) := by
  obtain ⟨a, h, h'⟩ := h
  refine ⟨fun n => (a n).pull g, ?_⟩
  simp only [map_pull]
  exact ⟨h.pull g, h'.pull g⟩

theorem cyl (h : AttainRel e f x y) (g : C) :
    AttainRel e f (S.ten.cyl g x) (T.ten.cyl g y) := by
  obtain ⟨a, h, h'⟩ := h
  refine ⟨fun n => (a n).cyl g, ?_⟩
  simp only [map_cyl]
  exact ⟨h.cyl g, h'.cyl g⟩

theorem rank (h : AttainRel e f x y) : rk x = rk y := by
  obtain ⟨a, ha, ha'⟩ := h
  exact tendsto_nhds_unique ha.tendsto_avg (by
    simpa only [map_avg] using ha'.tendsto_avg)

theorem dist_eq (h : AttainRel e f x y) (h' : AttainRel e f x' y') :
    dist x x' = dist y y' := by
  simp only [dist_eq_rdist, rdist_eq, (h.sup h').rank, (h.inf h').rank]

theorem uniq (h : AttainRel e f x y) (h' : AttainRel e f x y') : y = y' := by
  simpa using (h.dist_eq h').symm

theorem approx (h : AttainRel e f x y) : e.range.Approx x := by
  obtain ⟨a, ha, -⟩ := h
  exact (e.approx_range_iff x).mpr ⟨a, ha⟩

theorem of_approx (h : e.range.Approx x) : AttainRel e e x x := by
  obtain ⟨a, ha⟩ := (e.approx_range_iff x).mp h
  exact ⟨a, ha, ha⟩

theorem exists_related [T.Attained] (f : R.Emb T) (h : e.range.Approx x) :
    ∃ y, AttainRel e f x y := by
  obtain ⟨a, ha⟩ := (e.approx_range_iff x).mp h
  obtain ⟨y, hy⟩ := ((isCauchy_map f a).mpr ((isCauchy_map ..).mp ha.isCauchy)).exists_converges
  exact ⟨y, a, ha, hy⟩

end AttainRel
end Emb

namespace Sub

variable {U : S.Sub}

open Emb.AttainRel

/-- Iterated approximation flattens. -/
theorem Approx.trans {V : S.Sub} (h : ∀ ⦃X⦄ ⦃x : S.pred X⦄, V.mem x → U.Approx x)
    {x : S.pred X} (hx : V.Approx x) : U.Approx x := by
  intro ε hε
  obtain ⟨Y, p, hY, hp, dp⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨W, q, hW, hq, dq⟩ := h hp (ε / 2 * S.mass Y) (mul_pos (half_pos hε) hY)
  refine ⟨Y ⊗ₒ W, S.map (tAssoc X Y W).hom q,
    by rw [mass_tensor]; exact mul_pos hY hW, U.map _ hq, ?_⟩
  rw [← S.ten.cyl_assoc, S.dist_map_hom, mass_tensor]
  refine (dist_triangle _ (S.ten.cyl W p) _).trans_lt ?_
  rw [S.dist_cyl]
  calc
    _ < ε / 2 * S.mass Y * S.mass W + ε / 2 * S.mass Y * S.mass W :=
      add_lt_add (mul_lt_mul_of_pos_right dp hW) dq
    _ = _ := by ring

/-- Attainment closure consists of cuts sampled arbitrarily well. -/
theorem mem_attain_iff {x : S.pred X} : U.attain.mem x ↔ U.Approx x := by
  let e := U.incl
  let V : S.Sub := {
    mem := fun p => e.AttainRel e p p
    bot := fun {X} => by simpa using base (X := X) e e ⊥
    top := fun {X} => by simpa using base (X := X) e e ⊤
    sup := sup
    inf := inf
    map := fun g _ hp => hp.map g
    pre := fun g _ hp => hp.pre g
    cyl := fun g _ _ hp => hp.cyl g }
  have hr : e.range = U := Emb.range_incl U
  have hv : ∀ {X} {x : S.pred X}, V.mem x ↔ U.Approx x := by
    intro X x
    rw [← hr]
    exact ⟨approx, of_approx⟩
  have h : U.attain ≤ V :=
    attain_le (fun _ _ hp => hv.mpr (approx_of_mem hp)) fun _ _ hp =>
      hv.mpr (hp.trans (fun _ _ hq => hv.mp hq))
  exact ⟨fun hx => hv.mp (h hx), fun hx => U.attainClosed_attain (hx.mono U.le_attain)⟩

end Sub

namespace Emb

open AttainRel

/-- Extend across an embedding with attaining range. Target must be attained. -/
theorem extend_attain [T.Attained] {e : R.Emb S} (he : e.range.attain = ⊤)
    (f : R.Emb T) : ∃! g : S.Emb T, g.comp e = f := by
  have : ∀ {X} (x : S.pred X), ∃ y, AttainRel e f x y :=
    fun _ => exists_related f (Sub.mem_attain_iff.mp (by rw [he]; trivial))
  choose g hg using @this
  have hext : ∀ {X} (p : R.pred X), g (e p) = f p := by
    intro X p
    exact (hg (e p)).uniq (base e f p)
  let g' : S.Emb T := {
    app := g
    app_top := fun {X} => by simpa using hext (X := X) ⊤
    app_bot := fun {X} => by simpa using hext (X := X) ⊥
    app_sup p q := (hg _).uniq ((hg p).sup (hg q))
    app_inf p q := (hg _).uniq ((hg p).inf (hg q))
    app_map _ p := (hg _).uniq ((hg p).map _)
    app_pre _ p := (hg _).uniq ((hg p).pre _)
    app_cyl _ _ p := (hg _).uniq ((hg p).cyl _)
    rk_app p := (hg p).rank.symm }
  have hg' : g'.comp e = f := ext hext
  refine ⟨g', hg', fun g'' hg'' => ext_of_attain_top g'' g' he ?_⟩
  rintro _ _ ⟨p, rfl⟩
  change (g''.comp e) p = (g'.comp e) p
  rw [hg', show g''.comp e = f from hg'']

theorem app_mem_attain_image (e : S.Emb T) {U : S.Sub} {x : S.pred X} :
    (e.image U).attain.mem (e x) ↔ U.attain.mem x := by
  rw [Sub.mem_attain_iff, Sub.mem_attain_iff, Sub.approx_image_iff]

theorem attain_top_iff (e : S.Emb T) (U : S.Sub) :
    U.attain = ⊤ ↔ e.range ≤ (e.image U).attain := by
  constructor
  · rintro h _ _ ⟨x, rfl⟩
    rw [app_mem_attain_image, h]
    trivial
  · exact fun h => top_unique fun _ _ _ =>
      e.app_mem_attain_image.mp (h (e.app_mem_range _))

end Emb

namespace Sub

theorem attain_inclusion {U V : S.Sub} (h : U ≤ V) (hd : V ≤ U.attain) :
    (inclusion h).range.attain = ⊤ := by
  rw [V.incl.attain_top_iff, ← Emb.range_comp]
  have e : V.incl.comp (inclusion h) = U.incl := Emb.ext fun _ => rfl
  simpa only [e, Emb.range_incl]

/-- Extend an embedding through attainment closure. -/
theorem extend_attain (U : S.Sub) [T.Attained] (f : U.sys.Emb T) :
    ∃! g : U.attain.sys.Emb T, g.comp (inclusion U.le_attain) = f :=
  Emb.extend_attain (attain_inclusion _ le_rfl) f

end Sub
end OAI.NumberTheory.Langlands.WireSys
