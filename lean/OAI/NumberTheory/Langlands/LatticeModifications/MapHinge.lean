module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Rope
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cusp
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.GrillProof
import OAI.NumberTheory.Langlands.LatticeModifications.CatWords.SlotProduct
import OAI.NumberTheory.Langlands.Jordan.Subdivision
import OAI.Combinatorics.Langlands.GapSup

/-!
# The hinge: guarding one compact suffices

For a given small loss in trying to recover pressure by anchors,
it suffices to guard a single compact set of labels. For each tier
the guard is augmented by cheap cusp ports. Thus the gap estimate
holds for every tier; so also for the whole home domain, on which we
get reel existence at the same time.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Combinatorics.Langlands

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
open Set MGL

namespace OrderSheet
variable {U : UFrame I} {X : I → Type} {A : Type*} [Lattice A] [Ranked A]
  [Lowers A] [OrderBot A] [RankCC A]


lemma gap_iUnion (B : OrderSheet U X A) (comp : CompleteThrough A)
    {D : ℕ → Set (U.Sky X)} (o : ∀ k, IsOpen (D k)) (mono : Monotone D)
    {H : ℝ} (hH : 0 ≤ H) {ε : ℝ} {G : A}
    (tier : ∀ k, ∃ x, B.surface.Covers x (D k) (fun _ => H) ∧ gap x G ≤ ε) :
    let z := B.surface.env (⋃ k, D k) (fun _ => H)
    B.surface.Forms z (⋃ k, D k) (fun _ => H) ∧ gap z G ≤ ε := by
  let y k := B.surface.env (D k) (fun _ => H)
  choose x cx g using tier
  have f k := forms_of_covers (Soft.const (o k) H) (cx k)
  have le k : gap (y k) G ≤ ε := (gap_mono_left ((f k).le (cx k)) _).trans (g k)
  have m : Monotone y := fun i j l => (f i).extend (f j) (mono l)
  have bd : ∀ a ∈ range y, rk a ≤ ε + rk G := by
    rintro _ ⟨k,rfl⟩
    exact sub_le_iff_le_add.mp ((sub_rk_le_gap ..).trans (le k))
  obtain ⟨a,up,ap⟩ := directed_rank_limit _ (range_nonempty y)
    (directedOn_range.mpr m.directed_le) bd (comp H) (by
      rintro _ ⟨k,rfl⟩
      exact le_bot_iff.mp (((f k) H hH _).mpr
        (B.surface.covers_free (fun _ _ => sub_nonpos.mpr le_rfl))))
  have c : B.surface.Covers a (⋃ k, D k) (fun _ => H) :=
    Surface.covers_iUnion.mpr fun k => (f k).covers.up (up (mem_range_self k))
  have form := forms_of_covers (Soft.const (isOpen_iUnion o) H) c
  refine ⟨form,(gap_mono_left (form.le c) _).trans ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨_,⟨k,rfl⟩,lt⟩ := ap δ hδ
  rw [add_comm]
  exact (gap_triangle ..).trans (add_le_add lt.le (le k))

end OrderSheet

namespace Anchor
open Filter
variable {a : S.QuakeShape}

def Banner.cost (b : Banner l a) (q : Fare) : ℝ :=
  let jac := ∏ i, b.w i ^ S.clock.dim i
  let s x := x ^ S.clock.totalDim / S.clock.totalDim.factorial / jac
  s q.1 * s q.2

lemma Banner.rent_product (b : Banner l a) (q : Fare) (p : Portico S) :
    (p.left b.w).rent q.1 * (p.right b.w).rent q.2 = b.cost q * p.bill := by
  dsimp [Blot.rent, Blot.jac, Blot.area, Portico.left, Portico.right,
    Banner.cost, Portico.bill, area]
  ring


variable {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}

variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}
variable {n : Bower l a} {m : Mode n} {f : Fleet A p}
  {M j t : ℝ} {Ω : Plaque S}

variable [VelocityKit.{0}]

variable {e : Episode I l a}
  {T : f.Round I} {h : T.Valid e.r e.U e.A}
  {P : e.press T b} {v : Viewport e.U}

variable (e T) [∀ i, Subsingleton (Eval (T.C i))]

lemma Episode.sale_rate (hf : f.Rigorous) (issues : P.Offers e.U)
    (part : Partition b.x b.z e.X e.Y e.A)
    {d : b.Plaint e.r.v} (good : d.Valid e.U) (v : Viewport e.U) :
    ((e.c T).sound v).Rate (P.sale part d) (e.sigma * (b.cost d.q * d.port.bill)) := by
  obtain ⟨w⟩ := (T.vocally (S := S) hf).split e.r part.cat part.apart
  let r := issues.red good.reads good.nears
  let z := issues.blue good.reads good.nears
  have eq : r.coupon z w.pair d.q = P.sale part d := w.top _ _
  have g := r.coupon_rate z (q := d.q) (v := v) w.pair good.fits.left good.fits.right
  rw [eq] at g
  rw [sigma, part.cat.slot_sigma _ part.apart, ← b.rent_product, mul_mul_mul_comm]
  exact g

namespace Rope

variable (r : Rope f b K M j t Ω m)

def fee : ℝ := ∑ q ∈ r.grid, max r.w 0 * b.cost (qfare q)

private lemma spend (hf : f.Rigorous) (issues : P.Offers e.U)
    (part : Partition b.x b.z e.X e.Y e.A)
    {ι : Type} [Fintype ι] {s : ι → b.Stall e.r.v} (valid : ∀ i, (s i).Valid e.U)
    (G : ((e.c T).sound v).Pic ((e.c T).bus v)) :
    ∃ X, G ≤ X ∧ gap X G ≤ e.sigma * r.fee * ∑ i, (s i).port.bill ∧
      ∀ i q, q ∈ r.grid →
        e.tube T v r.w (P.sale part ((s i).plaint (qfare q))) ≤ X := by
  let U i q := e.tube T v r.w (P.sale part ((s i).plaint (qfare q)))
  refine ⟨(Finset.univ.sup fun i => r.grid.sup (U i)) ⊔ G, le_sup_right, ?_, ?_⟩
  · rw [gap_sup₂_eq, Finset.mul_sum]
    apply (gap_sup_left ..).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [fee, Finset.mul_sum, Finset.sum_mul]
    apply (gap_sup_left ..).trans
    refine Finset.sum_le_sum fun q hq => ?_
    apply (gap_anti_right bot_le _).trans
    have good : ((s i).plaint (qfare q)).Valid e.U :=
      ⟨(valid i).reads, r.fits q hq, (valid i).nears⟩
    rw [gap, inf_bot_eq, mul_assoc, mul_assoc, mul_left_comm e.sigma]
    have eq : rk (⊥ : ((e.c T).sound v).Pic ((e.c T).bus v)) = 0 := by simp
    rw [eq, sub_zero]
    exact ((e.sale_rate T hf issues part good v).length (v.wide r.w)).le
  · intro i q hq
    apply le_sup_of_le_left
    exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := U i) hq)

def Lock (C : Set (AutoSpace S.n F)) (ε : ℝ) : Prop :=
  ∀ {I} (e : Episode I l a) (book : e.Booked b K M),
    b.Timed m r.sketch.H e.U e.r.v →
    ∀ {v : Viewport e.U}, (∀ i, v.width i = 1) →
    ∀ {W}, W ⊆ (Ω : Set (Offset S.n F)) →
    ∀ {ι} [Fintype ι] {s : ι → b.Stall e.r.v},
      (∀ i, (s i).Valid e.U) →
      r.sketch.Guard e.U C W s →
    ∀ (T : f.Round I) [∀ i, Subsingleton (Eval (T.C i))]
      (h : T.Valid e.r e.U e.A) {P : e.press T b},
      P.Offers e.U →
    ∀ G, (∀ i q, q ∈ r.grid →
        e.tube T v r.w (P.sale book.part ((s i).plaint (qfare q))) ≤ G) →
      let D := e.r.Home e.U e.A
      (e.c T).HasReel h v D b.x b.z b.w t W (j*t) ∧
      gap ((e.c T).reel h v D b.x b.z b.w t W (j*t)) G ≤ e.sigma * ε

variable [HaveLocale]

theorem lock (hf : f.Rigorous) (eq : b.root = n.ref) (jt : 0 ≤ j*t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, IsCompact C ∧ r.Lock C ε := by
  have pos : 0 < |r.fee| + 1 := by positivity
  obtain ⟨C,c,cheap⟩ := r.sketch.cheap b eq Ω.isJordan.compact (div_pos hε pos)
  refine ⟨C,c,?_⟩
  intro I e book tim v hv W sub ι _ s valid guarded T _ h P issues G le
  have := book.ci
  let D k := e.strip v k b t W
  have o k : IsOpen (D k) := Station.isOpen_link_inlet (e.r.isOpen_berth ..)
  have mono : Monotone D := fun _ _ l =>
    Station.inlet_mono (e.r.berth_mono _ _ l) (Subset.refl _)
  have un : (⋃ k, D k) = e.field v b t W := by
    ext x
    simp only [D, Episode.strip, Episode.field, Station.inlet, mem_iUnion, mem_inter_iff,
      Station.mem_home, ← exists_and_right]
    rfl
  suffices tier : ∀ k, ∃ x, (e.Surf T h v).Covers x (D k) (fun _ => j*t) ∧ gap x G ≤ e.sigma * ε by
    have g := OrderSheet.gap_iUnion _ (Snapshot.completeThrough _) o mono jt tier
    rw [un] at g
    exact g
  intro k
  obtain ⟨β,inst,w,valid',cost,guarded'⟩ :=
    cheap _ (S.levels.isCompact (r.tier k)) tim
  obtain ⟨x,g,err,l⟩ := r.spend e T hf issues book.part valid' G
  refine ⟨x,?_,err.trans ?_⟩
  · refine r.capture e book tim hv sub (k := k) (s := Sum.elim s w) ?_
      (guarded.augment (guarded'.mono (Subset.refl _) (sub.trans subset_closure))) T h issues ?_
    · rintro (i|i)
      · exact valid i
      · exact valid' i
    · rintro (i|i) q hq
      · exact (le i q hq).trans g
      · exact l i q hq
  · have le' : r.fee ≤ |r.fee| + 1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ e.sigma_pos.le
    apply (mul_le_mul le' cost (Finset.sum_nonneg fun _ _ =>
      mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg) pos.le).trans
    rw [mul_div_cancel₀ _ pos.ne']

omit [VelocityKit] [HaveLocale] [∀ i, Subsingleton (Eval (T.C i))] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Episode.tube_le_pile
    {α β : Type} [Fintype β] (u : α → T.Slices e.r e.A)
    (g : β → α) (w : ℝ) {x : α} (i : β) (eq : g i = x) :
    e.tube T v w (u x) ≤ e.pile T v w (fun i => u (g i)) := by
  subst x
  exact Finset.le_sup (f := fun i => e.tube T v w (u (g i))) (Finset.mem_univ i)

theorem hinge
    (G : Finset (Subgroup l.J)) (hG : ∀ K ∈ G, IsCompact (K : Set l.J))
    (hf : f.Rigorous) (eq : b.root = n.ref) (jt : 0 ≤ j*t)
    {ε : ℝ} (hε : 0 < ε) {Λ : Plaque S} {W : Plaque S} (sub : W ≤ Ω)
    (fine : closure (W : Set (Offset S.n F)) ⊆ interior (Λ : Set (Offset S.n F))) :
    ∃ k : Card b m Λ, k.Spacious G ∧ k.H = r.sketch.H ∧
      ∀ {I} (e : Episode I l a) (book : e.Booked b K M),
        b.Timed m k.H e.U e.r.v →
        ∀ {v : Viewport e.U}, (∀ i, v.width i = 1) →
        ∀ {ι} [Fintype ι] {s : ι → b.Stall e.r.v}, k.Play e.U s →
        ∀ (T : f.Round I) [∀ i, Subsingleton (Eval (T.C i))]
          (h : T.Valid e.r e.U e.A) {P : e.press T b},
          P.Offers e.U →
          let D := e.r.Home e.U e.A
          (e.c T).HasReel h v D b.x b.z b.w t W (j*t) ∧
          gap ((e.c T).reel h v D b.x b.z b.w t W (j*t))
            (e.pile T v r.w fun i => P.sale book.part (k.plaint s i)) ≤ e.sigma * ε := by
  obtain ⟨C,c,lock⟩ := r.lock hf eq jt hε
  obtain ⟨qs,good,room,guarded⟩ := r.sketch.spacious b hG c W.isJordan.compact fine
  let k : Card b m Λ := ⟨_,r.sketch.pos,_,r.sketch.margin,qs,good,_,r.fits⟩
  refine ⟨k,room,rfl,?_⟩
  intro I e book tim v hv ι _ s play T _ h P issues
  refine lock e book tim hv sub play.valid
    ((guarded tim play.served).mono (Subset.refl _) subset_closure) T h issues _ ?_
  intro i q hq
  exact e.tube_le_pile T (P.sale book.part) (k.plaint s) r.w
    (x := (s i).plaint (qfare q)) (i,⟨q,hq⟩) rfl

variable {e T}

/-- Reel supply, also for submasks. -/
theorem hasReel (hf : f.Rigorous) (eq : b.root = n.ref) (jt : 0 ≤ j*t)
    (book : e.Booked b K M) (tim : b.Timed m r.sketch.H e.U e.r.v)
    (hv : ∀ i, v.width i = 1) (issues : P.Offers e.U)
    {W : Plaque S} (sub : W ≤ Ω) :
    (e.c T).HasReel h v (e.r.Home e.U e.A) b.x b.z b.w t W (j*t) := by
  obtain ⟨Λ,o,s,-⟩ := Jordan.exists_between (Offset.Haar S.n F S.b)
    W.isJordan.compact isOpen_univ (subset_univ _)
  rw [← o.interior_eq] at s
  obtain ⟨k,-,kH,p⟩ := r.hinge ∅ (by simp) hf eq jt one_pos sub s
  rw [← kH] at tim
  exact (p e book tim hv (k.play_actual eq tim) T h issues).1

end Rope
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
