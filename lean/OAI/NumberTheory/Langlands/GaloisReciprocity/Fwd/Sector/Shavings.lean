module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Broach
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Incidence
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Naturality
import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Shavings of a tape

Broaching out the layer between endpoints of the ruler.
We get a valid tape on each shaving (here before amplifying
back to unit multiplier), and compatible projections.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac ComplexConjugate

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {s : Signal}
  {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
  {w : Paint r Trial} {q : Probe L} {t : SlotTape R L Trial} {I : A → t.base.Cut}
  {B C : Box L} {U : Set Nat.Primes} {p : Nat.Primes} {j : ℤ} {d : ℝ}

structure Backlit (P : PrimePlaces R) (U : Set Nat.Primes) (w : Paint r Trial)
    (t : SlotTape R L Trial) (I : A → t.base.Cut) : Prop where
  valid : t.Valid P U (w.mass ⊤)
  one : t.mult = 1
  coat : Coating w t I
  clear (x) : t.base.Clear (I x)

/-- Broach with designated endpoints. -/
structure Shaving (I : A → t.base.Cut) (l : Layer A) extends Broach t.base where
  low : toBroach.lo = I l.lo
  high : toBroach.hi = I l.hi
  neutral : tgt.Neutral

theorem Backlit.shaving (h : Backlit P U w t I) (l) : Nonempty (Shaving I l) := by
  obtain ⟨b,y,z,n⟩ := Broach.available h.valid.neutral (h.coat.mono l.lt.le)
    (h.clear _) (h.clear _)
  exact ⟨⟨b,y,z,n⟩⟩

def Shaving.tape {l} (b : Shaving I l) (r : Ruler A) : SlotTape R L Trial where
  base := b.tgt
  width := t.width
  mult := r.width l
  slot B := b.route (t.slot B)
  mark B := (t.mark B).image b.route


private theorem fill (bw : 0 < L) {s : Finset (Box L)} {d} (hs : Family d s) :
    ∃ t ⊇ s, Family d t ∧ ∑ B ∈ t, B.mass = d := by
  classical
  rcases hs.2.eq_or_lt with e|e
  · exact ⟨s,le_rfl,hs,e⟩
  obtain ⟨x,hx⟩ := (s.finite_toSet.image (fun B => B.band.hi)).bddAbove
  obtain ⟨B,m,k⟩ := exists_box_at bw (sub_pos.mpr e) x
  have away C (hc : C ∈ s) : Apart C B :=
    Apart.of_le ((hx ⟨C,hc,rfl⟩).trans (by linarith))
  have eq : ∑ C ∈ insert B s, C.mass = d := by
    rw [Finset.sum_insert (by intro h; exact (away B h).ne rfl), m, sub_add_cancel]
  refine ⟨_,Finset.subset_insert _ _,⟨?_,eq.le⟩,eq⟩
  rw [Finset.coe_insert]
  rintro _ (rfl|a) _ (rfl|b) h
  · exact (h rfl).elim
  · exact (away _ b).symm
  · exact away _ a
  · exact hs.1 a b h

namespace Backlit

variable (h : Backlit P U w t I) {l : Layer A} (b : Shaving I l)
include h

private theorem optic_lo : t.Optic b.lo := by rw [b.low]; exact h.coat.optic _
private theorem optic_hi : t.Optic b.hi := by rw [b.high]; exact h.coat.optic _


private theorem rank : rk (⊤ : b.tgt.Cut) = r.width l * t.width := by
  rw [← b.top,b.router.rank,inf_top_eq,inf_top_eq,b.high,b.low,
    h.coat.rk_eq,h.coat.rk_eq,Ruler.width]
  ring

private theorem ct (hb : B.mass ≤ t.width) x : rk (I x ⊓ t.slot B) = B.mass * r.cut x := by
    rw [(h.coat.optic x).split.density h.valid.toValid hb,h.coat.rk_eq,
      mul_div_cancel_left₀ _ h.valid.width_pos.ne']

private theorem volume (hb : B.mass ≤ t.width) :
    rk (b.route (t.slot B)) = r.width l * B.mass := by
  rw [b.router.rank,b.high,b.low,h.ct hb,h.ct hb,Ruler.width]
  ring

private theorem indep {s} (hs : Family t.width s) :
    s.SupIndep (fun B => b.route (t.slot B)) := by
  obtain ⟨u,sub,g,e⟩ := fill h.valid.bw hs
  refine Finset.SupIndep.subset ?_ sub
  refine Finset.supIndep_of_sum_le_rk_sup (Sb.rk_bot _) ?_
  have top := b.router.trim ⊤
  rw [inf_top_eq,b.top] at top
  rw [← b.router.unions u, (h.optic_hi b).family h.valid g e,top,h.rank,
    Finset.sum_congr rfl (fun _ hb => h.volume b (g.fit hb)), ← Finset.mul_sum,e]


omit h in
private theorem gr_pair {X Y : Type*} [Lattice X] [BoundedOrder X] [Ranked X]
    [Lattice Y] [BoundedOrder Y] [Ranked Y] {i k x y : X} {g : X → Y}
    (f : Router i k g) (d : Disjoint x y) (a : Meter.Binary x y i) (c : Meter.Binary x y k) :
    Disjoint (g x) (g y) := by
  rw [disjoint_iff]
  have sum (z) (p : Meter.Binary x y z) :
      rk (z ⊓ x) + rk (z ⊓ y) = rk z + rk (⊥ : X) := by
    rw [← rk_sup_add_rk_inf,p,(d.mono inf_le_right inf_le_right).eq_bot]
  have eq := rk_sup_add_rk_inf (g x) (g y)
  rw [← f.union,c,f.rank,inf_idem,inf_eq_left.mpr f.le,f.rank,f.rank] at eq
  exact (eq_of_le_of_rk_ge bot_le (by rw [f.zero]; linarith only [eq,sum i a,sum k c])).symm

variable [∀ p, (P.spec p).Good]
local notation "sp" => P.sp p 0 d

private theorem wet_slot (hp : p ∈ U) (hd : 0 < d) (hb : B.mass ≤ t.width) :
    sp b.tgt (b.route (t.slot B)) =
      b.wet (P.place p) 0 d (sp t.base (t.slot B)) := by
  have k y (o : t.Optic y) :
      sp t.base (y ⊓ t.slot B) = sp t.base y ⊓ sp t.base (t.slot B) := by
    rcases hb.eq_or_lt with e|e
    · rw [h.valid.slot_full e]; simp [PrimePlaces.sp]
    exact h.valid.sp_inf_slot o hp e hd
  exact (b.specializes 0 d (P.spec p) (k _ (h.optic_lo b)) (k _ (h.optic_hi b))).symm

private theorem scalar : (b.tape r).toSlotScalar.Rich P U where
  bw := h.valid.bw
  neutral := b.neutral
  width_pos := h.valid.width_pos
  mult_pos := r.width_pos l
  rank := by exact (Sb.rk_top b.tgt.gen).symm.trans (h.rank b)
  mono le hb := b.router.mono (h.valid.mono le hb)
  slot_rank hb := h.volume b hb
  indep a := h.indep b a
  lens := by
    intro p j B C d hp hj hb hc z
    change P.sp p 0 d b.tgt (b.route _) ≤ P.sp p 0 d b.tgt (b.route _)
    rw [h.wet_slot b hp z.pos hb,h.wet_slot b hp z.pos hc]
    exact (b.wetRouter 0 d (P.spec p)).mono (h.valid.lens hp hj hb hc z)
  short := h.valid.short
  local_pair := by
    intro p B C d hp pair off hd
    change Disjoint (P.sp p 0 d b.tgt (b.route _)) (P.sp p 0 d b.tgt (b.route _))
    rw [h.wet_slot b hp hd pair.left_lt.le,h.wet_slot b hp hd pair.right_lt.le]
    have k := h.valid.local_pair hp pair off hd
    exact gr_pair (b.wetRouter 0 d (P.spec p)) k
      (((P.spec p).spMono ..).binary k ((h.optic_lo b).split.binary pair))
      (((P.spec p).spMono ..).binary k ((h.optic_hi b).split.binary pair))


section
omit [∀ p, (P.spec p).Good]

theorem dry (hb : B.mass < t.width) : (t.mark B).Image b.route :=
  b.router.image_split
    (by rw [h.valid.carrier hb]; exact (h.optic_hi b).splits hb)
    (by rw [h.valid.carrier hb]; exact (h.optic_lo b).splits hb)

private theorem car (hb : B.mass < t.width) :
    ((t.mark B).image b.route).carrier = b.route (t.slot B) := by
  rw [(h.dry b hb).carrier,h.valid.carrier hb]

private theorem law (hb : B.mass < t.width) :
    ((t.mark B).image b.route).law = w.law l := by
  have pos := mul_pos (r.width_pos l) B.mass_pos
  have : IsProbabilityMeasure ((t.mark B).image b.route).law := by
    apply PMeter.prob
    rw [h.car b hb]
    intro k
    rw [← h.volume b hb.le, k, Sb.rk_bot] at pos
    exact pos.false
  ext E he
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((t.mark B).image b.route).law.real E = (w.law l).real E
  have k := ((t.mark B).image b.route).rk_cell he
  rw [Sb.rk_bot,sub_zero,sub_zero,h.car b hb,(h.dry b hb).cell,h.volume b hb.le,
    b.router.rank,b.high,b.low,h.coat.cell _ hb he,h.coat.cell _ hb he] at k
  apply mul_left_cancel₀ pos.ne'
  rw [w.real l he, ← k,mul_comm (r.width l),mul_assoc,r.width_slope,mul_sub]

end


private theorem wet (hp : p ∈ U) (hb : B.mass < t.width) (hd : 0 < d) :
    (t.markAt P p d B).Image (b.wet (P.place p) 0 d) := by
  have aux x (o : t.Optic x) :
      (t.markAt P p d B).Splits (sp t.base x ⊓ (t.markAt P p d B).carrier) := by
    rw [h.valid.markAt_carrier hp hb hd,← h.valid.sp_inf_slot o hp hb hd]
    exact h.valid.markAt_splits o hp hb hd
  exact (b.wetRouter 0 d (P.spec p)).image_split (aux _ (h.optic_hi b)) (aux _ (h.optic_lo b))

private theorem aperture (hp : p ∈ U) (hb : B.mass < t.width) (hd : 0 < d) :
    ((b.tape r).mark B).Image (sp b.tgt) ∧
    (b.tape r).markAt P p d B = (t.markAt P p d B).image (b.wet (P.place p) 0 d) := by
  have k x :
      ((t.markAt P p d B).image (b.wet (P.place p) 0 d)).cell x =
        sp b.tgt (((t.mark B).image b.route).cell x) := by
    by_cases hx : MeasurableSet x
    swap
    · rw [PMeter.cell_not_meas _ hx, PMeter.cell_not_meas _ hx]
      simp [PrimePlaces.sp]
    rw [(h.wet b hp hb hd).cell,h.valid.markAt_cell hp hb hd,(h.dry b hb).cell]
    exact b.specializes _ _ (P.spec p) (h.valid.sp_inf_cell (h.optic_lo b) hp hb hd hx)
      (h.valid.sp_inf_cell (h.optic_hi b) hp hb hd hx)
  exact ⟨⟨_,k⟩, PMeter.image_unique k⟩


theorem wet_lens (z : t.Reads U p j B C d) :
    (t.lensPair P p d B C).Image (b.wet (P.place p) 0 d) := by
  have aux x (o : t.Optic x) :
      (t.lensPair P p d B C).Splits
        (sp t.base x ⊓ (t.lensPair P p d B C).carrier) := by
    rw [h.valid.lensPair_carrier z, ← h.valid.sp_inf_slot o z.mem z.src z.pos]
    exact h.valid.lensPair_splits o z
  exact (b.wetRouter 0 d (P.spec p)).image_split (aux _ (h.optic_hi b)) (aux _ (h.optic_lo b))

theorem lens_eq (z : t.Reads U p j B C d) :
    (b.tape r).lensPair P p d B C =
      (t.lensPair P p d B C).image (b.wet (P.place p) 0 d) := by
  rw [SlotTape.lensPair,(h.aperture b z.mem z.src z.pos).2,(h.aperture b z.mem z.tgt z.pos).2]
  exact ((h.valid.fits z).image_pair (b.wetRouter 0 d (P.spec p)).mono (h.wet_lens b z)
    (h.wet b z.mem z.tgt z.pos)).symm

theorem shavings : (b.tape r).Valid P U (w.law l) where
  toRich := h.scalar b
  prob := inferInstance
  carrier hb := h.car b hb
  law hb := h.law b hb
  mark_mono le hb :=
    (h.dry b ((mass_mono le).trans_lt hb)).mono (h.dry b hb) b.router.mono
      (h.valid.mark_mono le hb)
  specializes hp hb hd := (h.aperture b hp hb hd).1

  fits := by
    intro p j B C d z
    have y : t.Reads U p j B C d := ⟨z.toLens,z.mem,z.src,z.tgt⟩
    rw [(h.aperture b y.mem y.src y.pos).2,(h.aperture b y.mem y.tgt y.pos).2]
    exact (h.valid.fits y).image (b.wetRouter 0 d (P.spec p)).mono (h.wet_lens b y)
      (h.wet b y.mem y.tgt y.pos)

omit [∀ p, (P.spec p).Good] in
theorem across {t' : SlotTape R L Trial} {I'}
    (v : Backlit P U w t' I') (b' : Shaving I' l)
    {f} (m : t.Projects t' f) (a : ∀ x, t.Agrees t' f (I x) (I' x)) :
    ∃ g, (b.tape r).Projects (b'.tape r) g := by
  have k x := SlotTape.Agrees.push (a x) h.valid v.valid (h.coat.optic x) (v.coat.optic x)
  obtain ⟨g,e,z⟩ := b.toBroach.across b'.toBroach m.integral
    (by rw [b.low,b'.low,k]) (by rw [b.high,b'.high,k])
  rw [b.high,b'.high] at z
  refine ⟨g,⟨m.width_le,rfl,e,?_⟩,?_⟩
  · intro B hb
    change B.mass ≤ t'.width at hb
    apply z
    refine eq_of_le_of_rk_ge ?_ ?_
    · exact le_inf ((f.gc.monotone_l inf_le_left).trans_eq (k _))
        ((f.gc.monotone_l inf_le_right).trans_eq (m.push hb))
    rw [((m.monicOn h.valid.toValid v.valid.toValid hb).mono (inf_le_right (a := I _))).rk_push,
      h.ct (hb.trans m.width_le),v.ct hb]

  · intro B hb s
    change g.push (((t.mark B).image b.route).cell s) =
      ((t'.mark B).image b'.route).cell s
    rw [(h.dry b (hb.trans_le m.width_le)).cell,(v.dry b' hb).cell]
    exact z _ _ (m.push_inf_cell h.valid v.valid (a _) hb s)

end Backlit

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
