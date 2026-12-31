module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Footage
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.MovesBasic
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Sweeps on vocal stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

open BLine ArithmeticIntersections.Reel FB Digit EN Lab Rates
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

lemma running (q : Singer R p C) (r : q.vocal.Runs q.choir) : (system C).Convolution := by
  let S : Study (Hall p) :=
    { region := ∅
      isOpen_region := isOpen_empty
      germ := fun _ => ⊥
      germ_congr := fun e => False.elim e
      eventually_germ := fun e => False.elim e
      germ_inv := fun e => False.elim e
      germ_root := fun e => False.elim e
      germ_tendsto_norm := fun e => False.elim e }
  obtain ⟨_,t,_⟩ := r S ∅ (fun _ e => False.elim e) isOpen_empty (Set.empty_subset _)
  intro _ _; exact t.valid.conv

variable {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}
variable {ι : Type} [Fintype ι] {J : ι → LeafJob h}
variable {D : Deck J p} {H c : ℝ}

structure Charts (D : Deck J p) (H c : ℝ) : Prop where
  pos : 0 < H
  exists_good : ∃ x, D.Good H c x

namespace Charts

variable (r : Charts D H c)
include r

@[instance_reducible] def pool : Pool where
  X := D.Seat
  Token := Routes J p
  admits := D.Fits H c
  H _ := H
  same x y := D.Good H c x ∧ D.Good H c y ∧ D.Same x y
  path x := D.Affine x ∧ ∃ k, ∀ t ∈ span, D.Fits H c (x t) k
  tiny t x y := D.Good H c x ∧ D.Good H c y ∧ D.Tiny H t x y ∧ t ∈ Set.Icc 0 1
  top := H
  exists_pair := r.exists_good
  pos _ := r.pos
  bound _ := le_rfl
  same_level e := ⟨e.1,e.2.1,rfl⟩
  path_level _ _ _ := rfl
  path_token e := e.2
  tiny_level e := ⟨e.1,e.2.1,rfl⟩
  tiny_range e := e.2.2.2

@[instance_reducible] def season (q : Singer R p C) : Season (Hall p) (system C) r.pool where
  arc T x :=
    q.vocal.Stage q.choir T ∧ D.Motion T.study T.U x ∧ ∀ z, pt z ∈ T.U → r.pool.active (x z)
  data s := ⟨s.1.valid,s.1.filmed,fun hz => s.2.2 _ hz,harmOn_const _⟩

@[instance_reducible] def lane (i : ι) : Lane r.pool (J i) p where
  loft := D.loft i
  seat x := x i
  route k := k i

omit [GenericKit] [LMS.CompletionTheory] [Fintype Leg] [Fintype ι] in
lemma warm (i : ι) {x} (hx : r.pool.active x) : (r.lane i).Warm x := by
  obtain ⟨_,hk⟩ := hx
  exact fun t => ⟨_,(hk i).holds t⟩


omit [Fintype ι] in
lemma valid [Digit.ShellAPI] (q : Singer R p C) (i : ι) :
    (r.lane i).Valid (q.ink (r.season q)) q.choir where
  pose hx u := ⟨(hx i).sane u,(hx i).bounded u,.inl ((hx i).holds u)⟩
  affine e := e.1 i
  tiny e := ⟨r.warm _ e.1,r.warm _ e.2.1,e.2.2.1 i⟩
  upper u :=
    letI : PPower p.val ((D.loft i).env u).lab :=
      inferInstanceAs (PPower p.val ((D.loft i).env u).Rel)
    q.record _ ((D.loft i).env u).lab (fun x : r.pool.X => (x i u).upper)
      (by
        rintro x ⟨_,hx⟩
        exact ((hx i).holds u).ready.upper.valid)
      (fun _ _ e => (e.2.2 i u).1)
      (fun _ e => (e.1 i u).upper)
      (fun _ _ a => ⟨a.1,(a.2.1 i).upper u⟩)
  lower u :=
    letI : PPower p.val ((D.loft i).env u).lab :=
      inferInstanceAs (PPower p.val ((D.loft i).env u).Rel)
    q.record _ ((D.loft i).env u).lab (fun x : r.pool.X => (x i u).lower)
      (by
        rintro x ⟨_,hx⟩
        exact ((hx i).holds u).ready.lower.valid)
      (fun _ _ e => (e.2.2 i u).2)
      (fun _ e => (e.1 i u).lower)
      (fun _ _ a => ⟨a.1,(a.2.1 i).lower u⟩)

lemma potential [SnapshotAPI]
    (q : Singer R p C) (run : q.vocal.Runs q.choir)
    {α ε : ℝ} {cost : Routes J p → ℝ → ℝ}
    (hc : ∀ k, ScanCost H (cost k)) {w}
    (cert : SweepCert (r.season q) α ε H D.correction cost w) :
    Potential D H α c ε cost w where
  valid _ := hc _
  estimate := cert.hit
  same hx hy e := (cert.same ⟨hx,hy,e⟩).symm
  tiny hx hy ht e := cert.move (.tiny ⟨hx,hy,e,ht⟩)
  affine {x _ _} e k ht := cert.move (Move.path (P := r.pool) (z := x) ⟨e,_,k⟩ ht)
  motion {S V x} ad sub op m g := cert.movie op (by
    intro U o s
    obtain ⟨T,h,rfl,rfl⟩ := run S U ad o (s.trans sub)
    exact ⟨T,rfl,SnapshotAPI.rules h.valid,h,fun i =>
      ⟨fun u => ((m i).upper u).mono s,fun u => ((m i).lower u).mono s⟩,fun z hz => g z (s hz)⟩)

end Charts

variable [VelocityKit.{0}] [SnapshotAPI] [Digit.ShellAPI]
  [KnifeAPI] [StuntAPI] [PrepAPI]

lemma Singer.swept (q : Singer R p C) (run : q.vocal.Runs q.choir)
    {w α ε : ℝ} (s : Schedule J w c α ε) (air : Air J q.vox) :
    Swept q.vox J α c ε := by
  refine Rates.swept _ _ (fun L P H hp b D => ?_)
  have hc := strumFee_scan q.vox J P hp.le H b
  by_cases g : ∃ x, D.Good H c x
  swap
  · exact ⟨0,{
      valid := fun _ => hc _
      estimate := fun h => (g ⟨_,_,h⟩).elim
      same := fun _ _ _ => rfl
      tiny := fun h => (g ⟨_,h⟩).elim
      affine := fun _ k _ => (g ⟨_,_,k 0 span_zero⟩).elim
      motion := fun _ _ _ _ _ => wpshOn_const (-0) }⟩
  let r : Charts D H c := ⟨hp,g⟩
  have a := q.show s (running q run) air P r.lane (r.valid q) (by
    rintro i x ⟨_,hx⟩
    exact (hx i).abs_correction_le)
  obtain ⟨p,k⟩ := a.sweep s.sweep hp (fun _ => rfl) b
  refine ⟨p,r.potential q run hc ?_⟩
  convert! k using 1
  ext z t
  rw [fee,q.dim,div_one]; rfl

universe u

lemma sweep_law [FeedbackKit] {f : Fleet R p}
    (hf : f.Rigorous) (run : f.Runs) : Fleet.SweepLaw.{u} f := by
  intro _ _ _ _ I U _ _ J jobs _ _ _ ha hb hc he
  filter_upwards [schedule jobs hc ha hb he,broadcast hf jobs] with i a b
  intro _ _ _ _ _ _ _ _ D hh
  obtain ⟨q,rfl,v,r⟩ := run hh
  obtain ⟨w,s⟩ := a
  exact Singer.swept ⟨q,v⟩ r s (b hh)

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
