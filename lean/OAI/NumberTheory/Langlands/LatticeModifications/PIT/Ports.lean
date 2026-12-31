module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Light
public import OAI.NumberTheory.Langlands.Sq.SqSquare

/-!
# Port ratios through fog

Good ports are required to satisfy PP bounds only in fog.
For such ports the light image of the pixel identifies as the
expected subquotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology ENNReal

variable {I : Type}

namespace Port

variable {p : Film} (a : Port p)

abbrev gapObj := (a.lo.proj.push a.hi).obj

def quotient : Mor a.hi.obj a.gapObj :=
  (a.lo.proj.push a.hi).lift (a.hi.incl ≫ₐ a.lo.proj) (by
    rw [Mor.range_seq, Sb.range_incl])

abbrev skim : Mor a.gapObj (p.incl a.value) :=
  (p.depth a.gapObj).range.proj

theorem quotient_incl :
    a.quotient ≫ₐ (a.lo.proj.push a.hi).incl = a.hi.incl ≫ₐ a.lo.proj :=
  Sb.lift_incl ..

theorem proj_eq : a.proj = a.quotient ≫ₐ a.skim := rfl

theorem quotient_epic : a.quotient.Epic := by
  rw [Mor.epic_iff_range]
  apply (a.lo.proj.push a.hi).incl_monic.push_injective
  rw [← Mor.range_seq, quotient_incl, Mor.range_seq, Mor.push_top, Sb.range_incl, Sb.range_incl]

theorem quotient_ker : a.quotient.ker = a.hi.incl.pull a.lo := by
  rw [← (a.lo.proj.push a.hi).incl_monic.ker_seq, quotient_incl, Mor.ker_seq, Sb.ker_proj]

end Port

namespace Ports

variable [Serre.Available.{0}]
variable {p : I → Film} (U : UFrame I) (a : Ports p)

abbrev base : (haze U p).world :=
  (haze U p).fuse.obj (fun i => (a i).X)
abbrev hi : Sb (a.base U) :=
  (haze U p).fuse.cut (fun i => (a i).hi)
abbrev lo : Sb (a.base U) :=
  (haze U p).fuse.cut (fun i => (a i).lo)

structure Good : Prop where
  incl : a.lo U ≤ a.hi U
  deep : ((haze U p).depth (a.base U)).push (a.hi U) ≤ a.lo U
  finite : (haze U p).Finite ((a.hi U).defect (a.lo U))

abbrev gapObj := (haze U p).fuse.obj (fun i => (a i).gapObj)
abbrev H := (haze U p).fuse.obj (fun i => (a i).hi.obj)
abbrev incl : Mor (a.H U) (a.base U) :=
  (haze U p).fuse.map (fun i => (a i).hi.incl)
abbrev quotient : Mor (a.H U) (a.gapObj U) :=
  (haze U p).fuse.map (fun i => (a i).quotient)

theorem ν_gapObj :
    (haze U p).ν (a.gapObj U) = (haze U p).ν ((a.hi U).defect (a.lo U)) :=
  (Fog.ν_cut_defect ..).symm

theorem incl_monic : (a.incl U).Monic :=
  (haze U p).map_monic (Eventually.of_forall fun _ => Sb.incl_monic _)

theorem range_incl : (a.incl U).range = a.hi U := by
  rw [incl, ← Fuse.cut_range]
  simp only [Sb.range_incl, hi]

theorem quotient_epic : (a.quotient U).Epic :=
  (haze U p).map_epic (Eventually.of_forall fun _ => Port.quotient_epic _)

theorem quotient_ker : (a.quotient U).ker = (a.incl U).pull (a.lo U) := by
  rw [quotient, ← Fuse.cut_ker]
  simp only [Port.quotient_ker, Fuse.cut_pull]

namespace Good

variable {U a} (h : Good U a)

include h in
theorem depth : (haze U p).depth (a.gapObj U) = 0 := by
  rw [← (a.quotient_epic U).cancel, Mor.seq_zero, Fog.natural,
    ← Mor.range_le_ker_iff, quotient_ker]
  rw [← Mor.push_le_iff, ← Mor.range_seq, ← Fog.natural, Mor.range_seq, range_incl]
  exact h.deep

include h in
theorem ok : (resin U p).ok (fun i => (a i).value) := by
  rw [resin, U.ranked_ok]
  have k : (haze U p).Finite (a.gapObj U) := by
    rw [Fog.Finite, ν_gapObj]
    exact h.finite
  exact (haze.finite_iff ..).mp k

abbrev joint :
    (haze U p).fuse.Seam (fun i => (p i).incl (a i).value) (light U p (pixel U a)) :=
  (amberPath p).joint U _ h.ok

def proj : Mor (a.H U) (light U p (pixel U a)) :=
  (haze U p).fuse.map (fun i => (a i).proj) ≫ₐ h.joint.iso.hom

def iso : IsoA (a.gapObj U) (light U p (pixel U a)) :=
  ((haze U p).skim_isIso (fun i => (a i).gapObj) h.depth).iso.trans h.joint.iso

theorem proj_eq : h.proj = a.quotient U ≫ₐ h.iso.hom := by
  unfold proj
  simp only [Port.proj_eq, Fuse.map_seq, Mor.seq_assoc]
  rfl

theorem proj_epic : h.proj.Epic :=
  h.proj_eq.symm ▸ (a.quotient_epic U).seq h.iso.hom_epic

def sq : Sq (a.base U) (light U p (pixel U a)) :=
  .span (a.incl U) h.proj (a.incl_monic U) h.proj_epic

theorem sq_hi : h.sq.hi = a.hi U := by
  rw [sq, Sq.span_hi, range_incl]

theorem sq_lo : h.sq.lo = a.lo U := by
  rw [sq, Sq.span_lo, h.proj_eq, h.iso.hom_monic.ker_seq, quotient_ker,
    Mor.push_pull, range_incl, inf_eq_left.mpr h.incl]

theorem has (x : El (a.H U)) : h.sq.has (a.incl U x) (h.proj x) :=
  Sq.span_has.mpr ⟨x,rfl,rfl⟩

include h in
theorem len_pixel :
    ENNReal.ofReal (len (amber U p).C (pixel U a)) =
      (haze U p).ν ((a.hi U).defect (a.lo U)) := by
  rw [← ν_light, ← (haze U p).ν_iso h.iso, ν_gapObj]

end Good
end Ports

/-! ## The graph through a short image -/

namespace Port

variable {p : Film} (a b : Port p) (f : Mor a.X b.X)

abbrev l : Mor (a.matchPair b f).obj a.hi.obj :=
  (a.matchPair b f).incl ≫ₐ bip.fst

abbrev r : Mor (a.matchPair b f).obj b.hi.obj :=
  (a.matchPair b f).incl ≫ₐ bip.snd

def ascend : Mor (a.matchPair b f).obj (p.incl (a.peak b f)) :=
  (a.line b f).lift ((a.matchPair b f).incl ≫ₐ bip.map a.proj b.proj)
    (by rw [Mor.range_seq, Sb.range_incl]; exact le_rfl)

theorem ascend_square :
    a.ascend b f ≫ₐ (a.line b f).incl =
      (a.matchPair b f).incl ≫ₐ bip.map a.proj b.proj :=
  Sb.lift_incl ..

theorem ascend_epic : (a.ascend b f).Epic := by
  rw [Mor.epic_iff_range]
  apply (a.line b f).incl_monic.push_injective
  rw [← Mor.range_seq, ascend_square, Mor.range_seq, Sb.range_incl, Mor.push_top, Sb.range_incl]
  rfl

theorem ascend_low :
    a.ascend b f ≫ₐ p.incl.map (a.low b f) = a.l b f ≫ₐ a.proj := by
  change _ ≫ₐ (a.line b f).incl ≫ₐ bip.fst = _
  rw [← Mor.seq_assoc, ascend_square, Mor.seq_assoc, bip.map_fst, l, Mor.seq_assoc]

theorem ascend_high :
    a.ascend b f ≫ₐ p.incl.map (a.high b f) = a.r b f ≫ₐ b.proj := by
  change _ ≫ₐ (a.line b f).incl ≫ₐ bip.snd = _
  rw [← Mor.seq_assoc, ascend_square, Mor.seq_assoc, bip.map_snd, r, Mor.seq_assoc]

private theorem mem_match {z} :
    z ∈ a.matchPair b f ↔
      f (a.hi.incl (bip.fst.act z)) = b.hi.incl (bip.snd.act z) := by
  change (bip.desc (a.hi.incl ≫ₐ f) (-b.hi.incl)).act z = 0 ↔ _
  rw [bip.desc_apply, Mor.seq_apply, Mor.neg_apply, ← sub_eq_add_neg, sub_eq_zero]

theorem lr : a.l b f ≫ₐ a.hi.incl ≫ₐ f = a.r b f ≫ₐ b.hi.incl := by
  apply Mor.ext; intro x
  simp only [l, r, Mor.seq_apply]
  exact (a.mem_match b f).mp (Sb.mem_iff.mpr ⟨x,rfl⟩)

theorem l_range : (a.hi.incl ≫ₐ f).pull b.hi ≤ (a.l b f).range := by
  intro x hx
  obtain ⟨y,e⟩ := Sb.mem_iff.mp (show (a.hi.incl ≫ₐ f) x ∈ b.hi from hx)
  have h : bip.pair x y ∈ a.matchPair b f := by rw [mem_match]; simpa using e.symm
  obtain ⟨z,hz⟩ := Sb.mem_iff.mp h
  exact ⟨z, by simp [l, hz]⟩

end Port

namespace Ports

variable [Serre.Available.{0}] (U : UFrame I)
variable {p : I → Film} (a b : Ports p) (f : ∀ i, Mor (a i).X (b i).X)

abbrev peak : (amber U p).C :=
  (resin U p).totalObj (fun i => (a i).peak (b i) (f i))

abbrev low : Mor (a.peak U b f) (pixel U a) :=
  (resin U p).totalMap _ _ (fun i => (a i).low (b i) (f i))

abbrev high : Mor (a.peak U b f) (pixel U b) :=
  (resin U p).totalMap _ _ (fun i => (a i).high (b i) (f i))

end Ports

namespace Ports.Good

variable [Serre.Available.{0}] {U : UFrame I}
variable {p : I → Film} {a b : Ports p} (ha : Good U a) (hb : Good U b)
  (f : ∀ i, Mor (a i).X (b i).X)

include ha hb in
theorem peak_ok : (resin U p).ok (fun i => (a i).peak (b i) (f i)) := by
  refine (resin U p).ok_monic
    (fun i => (p i).clear.liftMor ((a i).line (b i) (f i)).incl)
    (fun i => ?_) ((resin U p).ok_bip ha.ok hb.ok)
  exact Sb.incl_monic _

private theorem epic_l
    (h : ((haze U p).fuse.map f).push (a.hi U) ≤ b.hi U) :
    ((haze U p).fuse.map (fun i => (a i).l (b i) (f i))).Epic := by
  have k := (haze U p).fuse.cut_mono (fun i => (a i).l_range (b i) (f i))
  rw [Fuse.cut_range, Fuse.cut_pull, Fuse.map_seq] at k
  rw [Mor.epic_iff_range]
  refine top_unique (le_trans ?_ k)
  rw [← Mor.push_le_iff, Mor.push_top, Mor.range_seq]
  change ((haze U p).fuse.map f).push (a.incl U).range ≤ _
  rw [a.range_incl]
  exact h

private theorem square_of_diagram
    (k : ha.sq.Carries hb.sq ((haze U p).fuse.map f))
    {D : (haze U p).world} (l : Mor D (a.H U)) (r : Mor D (b.H U))
    (lr : l ≫ₐ a.incl U ≫ₐ (haze U p).fuse.map f = r ≫ₐ b.incl U)
    (hl : l.Epic)
    {P : (amber U p).C} (i : Mor P (pixel U a)) (j : Mor P (pixel U b))
    (u : Mor D (light U p P)) (hu : u.Epic)
    (e : u ≫ₐ (light U p).map i = l ≫ₐ ha.proj)
    (e' : u ≫ₐ (light U p).map j = r ≫ₐ hb.proj) :
    let g := Classical.epsilon fun g => i ≫ₐ g = j
    i.Epic ∧ i ≫ₐ g = j ∧
    ha.sq.Square hb.sq ((haze U p).fuse.map f)
      ((light U p).map g) := by
  intro f'
  obtain ⟨g,hg⟩ := (light_sat U p).full k.map
  have t : (l ≫ₐ ha.proj) ≫ₐ (light U p).map g = r ≫ₐ hb.proj := by
    rw [hg]
    apply Mor.ext; intro x
    have eq := congrArg (fun m => m.act x) lr
    simp only [Mor.seq_apply] at eq ⊢
    have z := k.square (ha.has (l x))
    rw [eq] at z
    exact hb.sq.uniq z (hb.has (r x))
  have q : i ≫ₐ g = j := by
    apply (light_sat U p).faithful
    rw [AF.map_seq, ← hu.cancel, ← Mor.seq_assoc, e, t, e']
  have q' : i ≫ₐ f' = j := Classical.epsilon_spec (p := fun g => i ≫ₐ g = j) ⟨g,q⟩
  have epic : i.Epic := by
    apply (light_sat U p).faithful.of_map_epic
    exact Mor.Epic.of_seq (f := u) (e.symm ▸ hl.seq ha.proj_epic)
  rw [epic.cancel.mp (q'.trans q.symm), hg]
  exact ⟨epic, q, k.square⟩

omit [Serre.Available] in
private theorem seam_eq {C : I → Ac.{0}} [∀ i, Abel (C i)] {D : Ac.{0}} [Abel D]
    {F : Fuse C D} {A B P Q : ∀ i, C i} {x y : D}
    (a : F.Seam P x) (b : F.Seam Q y)
    {u : ∀ i, Mor (A i) (P i)} {v : ∀ i, Mor (B i) (Q i)}
    {s : ∀ i, Mor (A i) (B i)} {t : ∀ i, Mor (P i) (Q i)} {k : Mor x y}
    (h : a.Arrow b t k) (e : ∀ i, u i ≫ₐ t i = s i ≫ₐ v i) :
    (F.map u ≫ₐ a.iso.hom) ≫ₐ k = F.map s ≫ₐ F.map v ≫ₐ b.iso.hom := by
  rw [Mor.seq_assoc, ← h.comm, ← Mor.seq_assoc, ← Fuse.map_seq, funext e,
    Fuse.map_seq, Mor.seq_assoc]

theorem span
    (h : ((haze U p).fuse.map f).push (a.hi U) ≤ b.hi U)
    (k : ((haze U p).fuse.map f).push (a.lo U) ≤ b.lo U) :
    (low U a b f).Epic ∧ low U a b f ≫ₐ flash U a b f = high U a b f ∧
    ha.sq.Square hb.sq ((haze U p).fuse.map f)
      ((light U p).map (flash U a b f)) := by
  let F := (haze U p).fuse
  have c : ha.sq.Carries hb.sq ((haze U p).fuse.map f) := by
    constructor
    · rw [ha.sq_lo,hb.sq_lo]; exact k
    · rw [ha.sq_hi,hb.sq_hi]; exact h
  let u := (amberPath p).joint U _ (ha.peak_ok hb f)
  refine square_of_diagram ha hb f c
    (F.map fun i => (a i).l (b i) (f i))
    (F.map fun i => (a i).r (b i) (f i))
    ?_ (epic_l f h) _ _
    ((F.map fun i => (a i).ascend (b i) (f i)) ≫ₐ u.iso.hom)
    (((haze U p).map_epic (Eventually.of_forall fun _ => Port.ascend_epic _ _ _)).seq
      u.iso.hom_epic) ?_ ?_
  · rw [Ports.incl, Ports.incl, ← Fuse.map_seq, ← Fuse.map_seq, ← Fuse.map_seq]
    exact congrArg _ (funext fun i => (a i).lr (b i) (f i))
  · exact seam_eq u ha.joint ((amberPath p).joint_arrow U _ _ (ha.peak_ok hb f) ha.ok
      (fun i => (a i).low (b i) (f i))) (fun i => (a i).ascend_low (b i) (f i))
  · exact seam_eq u hb.joint ((amberPath p).joint_arrow U _ _ (ha.peak_ok hb f) hb.ok
      (fun i => (a i).high (b i) (f i))) (fun i => (a i).ascend_high (b i) (f i))

theorem square
    (h : ((haze U p).fuse.map f).push (a.hi U) ≤ b.hi U)
    (k : ((haze U p).fuse.map f).push (a.lo U) ≤ b.lo U) :
    ha.sq.Square hb.sq ((haze U p).fuse.map f)
      ((light U p).map (flash U a b f)) :=
  (ha.span hb f h k).2.2

end Ports.Good

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
