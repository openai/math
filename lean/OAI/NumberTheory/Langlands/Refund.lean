module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop
public import OAI.NumberTheory.Langlands.AG.EStamp.Part
public import OAI.NumberTheory.Langlands.AG.StampIso
import OAI.NumberTheory.Langlands.AG.EStamp.Partition
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Refunds

Weak cost principle on two parts of a vertical charge. Also
`Day.clearance`: class restriction vanishes on stable closure of a
point of the opposite part; useful for premium moments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
open AG Space _root_.CategoryTheory

section
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

private lemma absent_int {e : EPic G} (h : e.Cut Set.univ) : e = 0 := by
  obtain ⟨L,rfl,s,hs,g⟩ := h
  let f := hs.hom
  -- As in Effective.of_empty
  have : IsIso f := by
    apply EQC.isIso_of_bijective
    intro A x
    obtain ⟨d,hd⟩ := (QC.Sec.away_mem_line (L := L.val) s x).mp (by intro p; rw [g]; trivial)
    change Function.Bijective (fun b : A => b • s.eval x)
    rw [← hd]
    exact Function.bijective_iff_has_inverse.mpr ⟨d.coeff,
      fun b => by rw [d.coeff_smul,d.coeff_vec]; exact mul_one b,
      fun _ => d.coeff_smul_vec _⟩
  exact L.cls_eq_zero_iff.mpr ⟨(asIso f).symm⟩

private lemma absent {x : EPicR G} (h : x.Shade Set.univ) : x = 0 := by
  obtain ⟨n,hn,l,e,g⟩ := h
  rw [absent_int g, map_zero, ← Nat.cast_smul_eq_nsmul ℝ] at e
  exact (smul_eq_zero.mp e).resolve_left (by positivity)
end

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
  {e f : VDivR M.param} {d : ℕ}

/-- The second is a disjoint part of the first. -/
structure Portion (M : Farm O) (e f : VDivR M.param) : Prop where
  eff : f.Eff
  below : (e-f).Eff
  apart : Disjoint (M.supp f) (M.supp (e-f))

lemma Portion.total (p : M.Portion e f) : e.Eff :=
  sub_add_cancel e f ▸ p.below.add p.eff

lemma Portion.compl (p : M.Portion e f) : M.Portion e (e-f) where
  eff := p.below
  below := by rw [sub_sub_cancel]; exact p.eff
  apart := by rw [sub_sub_cancel]; exact p.apart.symm

namespace Day

variable (h : M.Day d)
include h

lemma clearance (p : M.Portion e f)
    {Y : Space R.k} {H : GD Y} {a : Y ⟶ M.special.space} (b : H.Map M.special.gd a)
    {y} (hy : H.PrincipalPoint y) (ha : ptMap a y ∈ M.supp (e-f)) :
    EPicR.pull b (M.cl f) = 0 := by
  have sub := hy.range_subset b (h.closed p.below) (h.stable p.below) ha
  apply absent
  have g : ptMap a ⁻¹' (M.supp f)ᶜ = Set.univ := Set.eq_univ_of_forall (fun z =>
    Set.disjoint_left.mp p.apart.symm (sub ⟨z,rfl⟩))
  rw [← g]
  exact (h.shade p.eff).pull b

lemma refund (p : M.Portion e f) {x : EPicR M.special.gd}
    (hx : x ∈ M.special.gd.weak) {z : ℝ} (hz : 0 ≤ z)
    (hx' : x - z • M.cl e ∈ M.special.gd.weak) :
    x - z • M.cl f ∈ M.special.gd.weak := by
  rw [GD.mem_weak]
  intro b
  by_cases hb : b.pt ∈ M.supp (e-f)
  · have g : b.eval (M.cl f) = 0 := by
      change b.charge (EPicR.pull b.map _) = 0
      rw [h.clearance p b.map b.principal hb, map_zero]
    rw [map_sub,map_smul,g,smul_zero,sub_zero]
    exact GD.mem_weak.mp hx b
  · have g := GD.mem_weak.mp hx' b
    have i := h.weakAt p.below hb b rfl
    rw [map_sub,map_sub] at i
    rw [map_sub,map_smul] at g ⊢
    exact g.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_nonneg.mp i) hz) _)

lemma eval_hit (p : M.Portion e f) {t : M.param.Touch} {x} (hx : t.center = ptMap M.spIncl x)
    (hm : x ∈ M.supp f) : t.eval f = t.eval e := by
  have a := Set.disjoint_left.mp p.apart hm
  rw [h.mem_supp_iff hx p.below, not_lt] at a
  have c := t.eval_nonneg p.below.effective
  have b := a.antisymm c
  rw [map_sub] at b
  exact (sub_eq_zero.mp b).symm

lemma eval_miss {t : M.param.Touch} {x} (hx : t.center = ptMap M.spIncl x)
    (hf : f.Eff) (hm : x ∉ M.supp f) : t.eval f = 0 := by
  rw [h.mem_supp_iff hx hf,not_lt] at hm
  exact hm.antisymm (t.eval_nonneg hf.effective)

lemma quiet_diff (p : M.Portion e f) {t : M.param.Touch} (ht : t.eval f ≠ 0)
    (z : ℝ) : Mild t (z • M.cl (e-f)) := by
  have pos := lt_of_le_of_ne (t.eval_nonneg p.eff.effective) (Ne.symm ht)
  have hit := (t.center_mem h.good.toRegular p.eff).mpr pos
  intro x hx b hb
  have u : b.pt ∈ M.supp f := hb ▸ hx.mem_closed (p.eff.closed h.good.toRegular) hit
  have g : b.eval (M.cl (e-f)) = 0 := by
    change b.charge (EPicR.pull b.map _) = 0
    rw [h.clearance p.compl b.map b.principal, map_zero]
    rw [sub_sub_cancel]
    exact u
  rw [map_smul,g,smul_zero]

lemma mass_same (p : M.Portion e f)
    {C : M.Crop} (hc : C.Honest)
    {i} (ht : (C.row i).eval f ≠ 0)
    {ι : Type*} (x : ι → EPicR M.special.gd) (y : ι → ℝ) (ls : List ι) :
    C.mass (ls.map (fun j => x j - y j • M.cl f)) i =
      C.mass (ls.map (fun j => x j - y j • M.cl e)) i := by
  apply hc.mass_congr
  induction ls with
  | nil => exact .nil
  | cons j _ ih =>
    refine .cons ⟨?_,?_⟩ ih
    · rw [sub_sub_sub_cancel_left, ← smul_sub, ← map_sub]
      exact h.quiet_diff p ht _
    · rw [sub_sub_sub_cancel_left, ← neg_sub, ← smul_sub, ← neg_smul, ← map_sub]
      exact h.quiet_diff p ht _

end Day
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

namespace OAI.NumberTheory.Langlands.AG.EStamp
open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {r s : EStamp G} {t : Parameter G} {u : Parameter H}

lemma Part.vertical (p : r.Part s) (h : r.Vertical t) : s.Vertical t := by
  obtain ⟨a,g,-⟩ := p
  have v : (s.mul a).Vertical t := by intro _ _ _; rw [g.ideal]; exact h _ ‹_›
  exact (mul_vertical_iff.mp v).1

namespace Vertical
variable (v : s.Vertical t) (w : r.Vertical t)

def imprint : VDivR t := RealCoeff.of v.toVDiv

lemma imprint_eff : v.imprint.Eff := VDivR.eff_of v.effective

lemma imprint_supp (ht : t.Regular) : v.imprint.supp = s.supp :=
  (VDivR.supp_of ht v.effective).trans (v.supp ht)

lemma imprint_congr (h : s.Same r) : v.imprint = w.imprint :=
  congrArg _ (v.congr w h)

lemma imprint_mul : (v.mul w).imprint = v.imprint + w.imprint := by
  unfold imprint; rw [toVDiv_mul,map_add]

lemma imprint_pull {f : Y ⟶ X} (m : GD.Map H G f) (a : u.Away t f) :
    (v.pull m a).imprint = VDivR.pull m a v.imprint := by
  unfold imprint; rw [toVDiv_pull, VDivR.pull_of]

end Vertical
end OAI.NumberTheory.Langlands.AG.EStamp


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O} {d : ℕ} (h : M.Day d)
  {r s : EStamp M.gd} (v : s.Vertical M.param)

include h in
lemma supp_imprint : M.supp v.imprint = (s.pull M.gdSp).supp := by
  rw [s.pull_supp, Farm.supp, v.imprint_supp h.good.toRegular]

include h v in
lemma vertical_image :
    ptMap M.spIncl '' (s.pull M.gdSp).supp = s.supp := by
  rw [s.pull_supp]
  exact Set.image_preimage_eq_of_subset (v.imprint_supp h.good.toRegular ▸ h.sees v.imprint_eff)

include h in
lemma portion (p : s.Part r) : M.Portion v.imprint (p.vertical v).imprint := by
  obtain ⟨a,q,g,k⟩ := p.complement
  have e : v.imprint - (p.vertical v).imprint = (q.vertical v).imprint := by
    rw [sub_eq_iff_eq_add', ← EStamp.Vertical.imprint_mul]
    exact v.imprint_congr _ g.symm
  refine ⟨(p.vertical v).imprint_eff, e.symm ▸ (q.vertical v).imprint_eff, ?_⟩
  rw [e,h.supp_imprint,h.supp_imprint,r.pull_supp,a.pull_supp,k]
  exact Set.disjoint_left.mpr (fun _ x y => y.2 x)


include h in
lemma unpeel_subset (g : r.Vertical M.param)
    (k : (r.pull M.gdSp).supp ⊆ (s.pull M.gdSp).supp) :
    r.supp ⊆ s.supp := by
  rw [← h.vertical_image g]
  rw [s.pull_supp] at k
  exact Set.image_subset_iff.mpr k

include h in
lemma unpeel_disjoint (g : r.Vertical M.param)
    (k : Disjoint (r.pull M.gdSp).supp (s.pull M.gdSp).supp) :
    Disjoint r.supp s.supp := by
  rw [← h.vertical_image g]
  rw [s.pull_supp] at k
  exact Set.disjoint_left.mpr (by rintro _ ⟨y,hy,rfl⟩; exact Set.disjoint_left.mp k hy)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S}

private lemma Farm.Day.bind {M : Farm O} {d : ℕ} (h : M.Day d)
    (hi : ClosedImm M.spIncl) (hc : M.gdSp.Cart)
    {s : EStamp M.gd} (v : s.Vertical M.param)
    {u : Set M.special.space.Pt}
    (sub : u ⊆ (s.pull M.gdSp).supp)
    (closed : IsClosed u)
    (comp : IsClosed ((s.pull M.gdSp).supp \ u))
    (stable : M.special.gd.Stable u) :
    ∃ f, s.Part f ∧ (f.pull M.gdSp).supp = u := by
  have sub' : ptMap M.spIncl '' u ⊆ s.supp :=
    Set.image_subset_iff.mpr (by rw [← s.pull_supp M.gdSp]; exact sub)
  have comp' : IsClosed (s.supp \ ptMap M.spIncl '' u) := by
    rw [← h.vertical_image v, ← Set.image_sdiff hi.pt.injective]
    exact hi.pt.isClosedMap _ comp
  obtain ⟨f,p,e⟩ := s.exists_part sub' (hi.pt.isClosedMap _ closed) comp' (hc.image stable)
  exact ⟨f,p, by rw [f.pull_supp,e,Set.preimage_image_eq _ hi.pt.injective]⟩


lemma Model.bind {T : Trait S} (M : Model O T) (closed_sp : ClosedImm O.spIncl)
    {d} (h : M.farm.Day d)
    {s : EStamp M.gd} (v : s.Vertical M.param)
    {u : Set M.special.space.Pt}
    (sub : u ⊆ (s.pull M.gdSp).supp)
    (closed : IsClosed u)
    (comp : IsClosed ((s.pull M.gdSp).supp \ u))
    (stable : M.special.gd.Stable u) :
    ∃ f, s.Part f ∧ (f.pull M.gdSp).supp = u :=
  h.bind (closed_sp.base (pb.isPullback M.map O.spIncl).flip) (M.equivariant_spIncl.cart_of_level rfl) v sub closed comp stable

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

