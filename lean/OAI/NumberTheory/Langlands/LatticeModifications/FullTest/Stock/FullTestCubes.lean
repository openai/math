module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Inclusion

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Scans
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Reading.ReadsCube
import OAI.NumberTheory.Langlands.DG.EffTri
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.Cube.LayerEff
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arc

/-!
# Positivity criterion and explicit KS slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG cpx Cube

variable {n : ℕ}
variable [Serre.Available.{0}]

/-- A prescription passes positivity. -/
def Positive (S : Stock M) (X : Vtx n ⥤ S.Packet) : Prop :=
  ∀ {m u D r} (h : S.Proper u D),
  HasMass S.s m u.box r →
  (∀ v, Glint S.s m (u * (X.obj v).val)) →
  ∀ d, Acyclic (tot (h.reading.diagram X d))

variable {X : Vtx n ⥤ S.Packet}

theorem Positive.null (p : S.Positive X) (t : S.Detects) : S.test.null (tot X) := by
  refine (t.floats _).mp ⟨_,Usage.empty,fun x a _ h => ?_⟩
  rintro ⟨d,no⟩
  rw [Test.Reading.apply_tot] at no
  exact no (p h a.toOK.hasMass (fun v => glint a.toOK (d v)) d)

/-- Apply iteratively, e.g. to larger products of cubes. -/
theorem Positive.of_faces {X : Vtx (n+1) ⥤ S.Packet} (i : Fin (n+1))
    (p : ∀ b, S.Positive (faceF i b ⋙ X)) : S.Positive X := by
  intro m u D r h mass g d
  have f (b) : Acyclic (tot (faceF i b ⋙ h.reading.diagram X d)) :=
    p b h mass (fun _ => g _) (fun _ => d _)
  obtain ⟨_,t⟩ := Cube.tri i (h.reading.diagram X d)
  exact thick_acyclic.right ⟨_,_,t⟩ (f false) (f true)

theorem Positive.translate (p : S.Positive X) (b : S.Bright)
    {q} (k : ∀ v, Compatible q (X.obj v)) : S.Positive (acted X k) := by
  intro m u D r h mass g d
  let D' := fun t : S.Packet => Glint S.s m (u * q.val * t.val)
  have g' (v) : D' (X.obj v) := reassoc (g v)
  have h' : S.Proper (u*q.val) D' := proper (fun _ ok => b ok)
  refine Test.Reading.acyclic_tot_iso ?_ (p h' (mass_mul mass (broad q)) g' g')
  let rib (v) := Rib.assoc u.box q.val.box (X.obj v).val.box
  refine NatIso.ofComponents (fun v =>
    seeIso (b (g' v)) (b (g v)) (rib v).hom_inv (rib v).inv_hom)
    (fun {v w} e => ?_)
  change S.arrow (u*q.val) (X.map e) ≫ _ = _ ≫ S.arrow u (S.book.arrow _ _ _)
  rw [arrow_of (go_wl (S.book.go_rep _) _)]
  exact see_square (b (g' v)) (b (g' w)) (b (g v)) (b (g w)) (Rib.assoc_right _ _ _).symm

variable {c d : Convoy M Idle n}

theorem Cast.positive (p : S.Cast c) (t : S.Check)
    (r : S.book.Runs c.board) : S.Positive r.cube := by
  intro m u _ _ h _ g d
  rw [acyclic_tot_iff]
  have e : cellEdge (h.reading.diagram r.cube d) =
      fun _ _ v => S.reader.map _ _ (MX.wl u.box (c.board.map v.le)) := by
    funext a b v; exact h.arrow (d a) (d b) (r.go v.le)
  rw [e]
  exact t.cast p g

omit [Serre.Available.{0}]

/-- Repetition: base, multiplicities etc. may change, keep only hop
rows from original. No bound on multiplicity here; to apply positivity
the packet test on the result still applies. -/
theorem Cast.repeat_rows (p : S.Cast c) (w : d.fee = c.fee)
    (sub : ∀ᶠ i in S.U.f, ∀ j, ∃ k, c.hop i k = d.hop i j) :
    S.Cast d where
  motion m s := by
    rw [w]; apply p.motion
    filter_upwards [sub,s] with _ h ⟨j,e⟩
    rw [← e]; exact h _
  sound := by
    filter_upwards [sub,p.sound] with _ h g j
    obtain ⟨_,e⟩ := h j
    rw [← e]; apply g

private lemma tighten {X : Board M Idle n} (r : S.bookL.Runs X)
    (ok : ∀ v, S.OK (X.obj v)) : S.book.Runs X :=
  ⟨ok,fun e => goL.mpr (r.go e),r.comm⟩

theorem Cast.comm (p : S.Cast c) : c.board.Comm S.U where
  id v := by
    filter_upwards [p.sound] with i s j
    unfold MX.val MX.id Convoy.board Mat.id
    dsimp only
    congr 1
    funext k
    rw [(s k).id,Ent.wl_id]
  seq d e := by
    filter_upwards [p.sound] with i s j
    unfold MX.seq MX.val Convoy.board
    dsimp only
    rw [Mat.rows_seq_rows]
    congr 1
    funext k
    rw [← (s k).seq j d e, Ent.wl_seq]
    rfl

/-- Commutation already given. Only legality of vertices and
arrows needed. -/
theorem Cast.runsL (p : S.Cast c) (ok : ∀ v, S.OKL (c.board.obj v))
    (go : ∀ {a b} (d : a ≤ b), S.bookL.Go false (c.board.obj a) (c.board.obj b) (c.board.map d)) :
    S.bookL.Runs c.board where
  ok := ok
  go := go
  comm := p.comm

theorem Cast.runs (p : S.Cast c) (ok : ∀ v, S.OK (c.board.obj v))
    (go : ∀ {a b} (d : a ≤ b), S.book.Go false (c.board.obj a) (c.board.obj b) (c.board.map d)) :
    S.book.Runs c.board :=
  tighten (p.runsL (fun _ => okL (ok _)) (fun d => goL.mp (go d))) ok

section

variable {g : Rail M n} {θ : ℚ → Entry I Idle} {t : ℚ}

/-- Hops are slices of this rail ("consecutive strings"):
duration t fixed, start indices on all strings allowed
to vary by row and year. -/
def Slices (S : Stock M) (g : Rail M n) (t : ℚ) (c : Convoy M Idle n) :=
  ∀ᶠ i in S.U.f, ∀ k, ∃ b,
    c.hop i k = (g.rack i).hop (sectionAt (g.k i) t b) ∧
    ∀ j, b j + count (g.k i) t ≤ span (g.k i)

theorem Slices.cast (p : S.Slices g t c)
    (h : g.Licit S.E.loom θ ⊥) (t0 : 0 < t) (fee : c.fee = θ t) :
    S.Cast c where
  motion m s := by
    have r : ∀ᶠ i in S.U.f, ∃ b,
        m i = (g.rack i).hop (sectionAt (g.k i) t b) ∧
        ∀ j, b j + count (g.k i) t ≤ span (g.k i) := by
      filter_upwards [s,p] with _ ⟨k,e⟩ f; rw [← e]; exact f k
    obtain ⟨b,r⟩ := S.U.eventually_exists.mp r
    rw [fee]
    exact ⟨_,h.motion t t0 b (r.mono fun _ => And.right) m (r.mono fun _ => And.left)⟩
  sound := by
    filter_upwards [p,h.sound] with i f a k
    obtain ⟨b,e,_⟩ := f k; rw [e]
    refine ⟨a.rank,?_,fun j _ => a.id j _,fun j _ _ _ d w =>
      a.seq j (Arc.mono _ _ _ d) (Arc.mono _ _ _ w)⟩
    change deg ((sectionAt _ _ _ ⊥).biUnion _) = 0
    rw [Arc.bot, Finset.biUnion_empty, deg_empty]

private lemma level_mono {n} {v w : Vtx n} (d : v ≤ w) : level v ≤ level w := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := d i
  cases e₁ : v i <;> cases e₂ : w i <;> simp_all
  exact (by decide : ¬ true ≤ false) this

theorem Slices.runsL (p : S.Slices g t c) (h : g.Licit S.E.loom θ ⊥)
    (t0 : 0 < t) (fee : c.fee = θ t) (nn : 0 ≤ (θ t).width)
    (ok : ∀ v, S.OKL (c.board.obj v)) :
    S.bookL.Runs c.board := by
  refine (p.cast h t0 fee).runsL ok (fun d => goL.mp (go ?_ ?_))
  · exact add_le_add le_rfl (nsmul_le_nsmul_left (fee.symm ▸ nn) (level_mono d))
  apply MX.Uses.mono _ (.of_forall fun _ => bot_le)
  let G : Guard M := .ofRegion ⊥
  have v : G.Good S.U := Guard.good_ofRegion _
  change G.OK _ _
  filter_upwards [p,h.support,v] with i f a u j k l
  rcases eq_or_ne k l with rfl|z
  · rw [Upper.convoy_at]
    refine Guard.accepts_regrade (u.whisk ?_ _) _
    obtain ⟨b,e,_⟩ := f k
    rw [e]
    change G.accepts _ ((g.rack i).take _ _ _)
    unfold Rack.take
    split
    · exact Guard.accepts_regrade (G := G) (a _ _) _
    · exact u.zero ..
  · rw [show ((c.board.map d).val i j).at k l = 0 from Mat.rows_ne _ _ z]
    exact u.zero ..

theorem Slices.runs (p : S.Slices g t c) (h : g.Licit S.E.loom θ ⊥)
    (t0 : 0 < t) (fee : c.fee = θ t) (nn : 0 ≤ (θ t).width)
    (ok : ∀ v, S.OK (c.board.obj v)) :
    S.book.Runs c.board :=
  tighten (p.runsL h t0 fee nn (fun _ => okL (ok _))) ok

end
/-! Axis slicing on arbitrary disjoint bases -/

open scoped Ac in
private theorem Slices.travel {g : Rail M n} {θ : ℚ →+ Entry I Idle} {t : ℚ}
    (p : S.Slices g t c) (h : g.Licit S.E.loom θ ⊥) (a : S.Ideal)
    (tag : c.fee = θ t) (t0 : 0 < t) (dir : 0 ≤ S.E.head.lab (θ 1))
    (fee : S.E.GridFee θ) (budget : S.policy g.all)
    (base : S.OKL c.base)
    (apart : apartFrom S.s c.base.box.use g.all) :
    S.bookL.Runs c.board ∧
      ∀ v, S.OK c.base → S.OK (c.board.obj v) := by
  have linear (f : ℚ → Qty) (z : f 0 = 0) (w : ∀ x y, f (x+y) = f x + f y) :
      f t = t • f 1 := by
    let f' : ℚ →+ Qty := ⟨⟨f,z⟩,w⟩
    change f' t = t • f' 1
    simpa using map_rat_smul f' t 1
  have nn (i) : 0 ≤ (θ 1).width i := by
    by_cases r : i ∈ S.F
    · exact dir ⟨_,r⟩
    · exact ((fee 1).supports i r).ge
  have n : 0 ≤ (θ t).width := by
    rw [linear (fun t => (θ t).width) (by rw [map_zero];rfl) (by intros; rw [map_add];rfl)]
    exact fun i => mul_nonneg t0.le (nn i)
  suffices k : ∀ v, S.OKL (c.board.obj v) ∧ (S.OK c.base → S.OK (c.board.obj v)) from
    ⟨p.runsL h t0 tag n (fun _ => (k _).1),fun _ => (k _).2⟩
  have boost : ∀ᶠ i in S.U.f, ∀ k, S.OK c.base →
      c.base.tag.width ≤ (word ((c.base.box i).term k)).width := by
    by_cases h : S.OK c.base
    · exact h.term.mono fun _ m k _ => (m k).2.1
    exact .of_forall fun _ _ hk => (h hk).elim
  intro v
  let X := c.board.obj v
  let z := θ (level v • t)
  have zt : level v • c.fee = z := tag.symm ▸ (map_nsmul _ _ _).symm
  have app := base.approaches.add (fee (level v • t))
  have xt : X.tag = c.base.tag + z := congrArg (_ + ·) zt
  have w : ∀ᶠ i in S.U.f, ∀ k,
      let y := (X.box i).term k
      (deg (word y) = y.g ∧ X.tag.width + X.tag.width - X.tag.year i ≤ (word y).width ∧
        (word y).width ≤ X.tag.year i) ∧ (S.OK c.base → X.tag.width ≤ (word y).width) ∧
        word y ⊆ c.base.box.use i ∪ g.all i := by
    filter_upwards [h.sound,h.width,h.grows.eventually (Aligned.eventually_aligned t),
      p,apart,base.term,(fee (level v • t)).le,boost] with i s u al f d m le boost k
    obtain ⟨b,e,q⟩ := f k
    let y := (c.base.box i).term k
    let Y := (g.rack i).bag (sectionAt _ t b v)
    have D : Y ⊆ g.all i :=
      Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)
    have fr : Disjoint (word y) Y := d.mono (Batch.subset_use c.base.box _ k) D
    have w : Y.width = z.year i := by
      have r := Arc.Fits.width_section ⟨t0,al,q⟩ s.disj u v
      unfold z
      rw [map_nsmul]
      change Y.width = level v • (θ t).year i
      rw [linear (fun t => (θ t).year i) (by rw [map_zero];rfl)
        (by intros;rw [map_add];rfl)]
      exact r
    have eq : ((X.box i).term k).g = deg (word y ∪ Y) := by
      change y.g + (c.hop i k).gain v = _
      rw [deg_union fr,(m k).1,e]
      rfl
    dsimp only
    rw [word,eq,undeg_deg,Tokens.width_union fr,w,xt]
    refine ⟨⟨rfl,?_,add_le_add (m k).2.2 le_rfl⟩,
      fun b => add_le_add (boost k b) le,Finset.union_subset_union (Batch.subset_use _ _ _) D⟩
    change _ ≤ (word y).width + z.year i
    rw [Entry.width_add,Entry.year_add,Pi.add_apply]
    have l : z.width + z.width - z.year i ≤ z.year i :=
      sub_le_iff_le_add.mpr (add_le_add le le)
    exact le_trans (le_of_eq (by abel)) (add_le_add (m k).2.1 l)
  have sub := w.mono fun i g => Batch.use_subset X.box i (fun k => (g k).2.2)
  have u := (base.usage.union h.usage).mono sub
  suffices k : S.OKL X from
    ⟨k,fun h => ⟨⟨⟨k.approaches,k.allowed,w.mono fun _ g j =>
      ⟨(g j).1.1,(g j).2.1 h,(g j).1.2.2⟩⟩,k.usage,k.bound⟩,k.policy⟩⟩
  refine ⟨⟨⟨by rw [xt];exact app,u.toAllowed,w.mono fun _ g k => (g k).1⟩,u,?_⟩,
    a.mono (a.union base.policy budget) sub⟩
  obtain ⟨r,bound⟩ := base.bound
  refine ⟨r,?_⟩
  filter_upwards [bound,(p.cast h t0 tag).sound] with i u s
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) u
  change (M.bench i).rank (_ ⊗ₒ (c.hop i k).ped) ≤ _
  rw [Bench.rank_tensor,(s k).rank,mul_one]

theorem Slices.alongL {g : Rail M n} {θ : ℚ →+ Entry I Idle} {t : ℚ}
    (p : S.Slices g t c) (h : g.Licit S.E.loom θ ⊥) (a : S.Ideal)
    (tag : c.fee = θ t) (t0 : 0 < t) (dir : 0 ≤ S.E.head.lab (θ 1))
    (fee : S.E.GridFee θ) (budget : S.policy g.all)
    (base : S.OKL c.base)
    (apart : apartFrom S.s c.base.box.use g.all) :
    S.bookL.Runs c.board :=
  (p.travel h a tag t0 dir fee budget base apart).1

theorem Slices.along {g : Rail M n} {θ : ℚ →+ Entry I Idle} {t : ℚ}
    (p : S.Slices g t c) (h : g.Licit S.E.loom θ ⊥) (a : S.Ideal)
    (tag : c.fee = θ t) (t0 : 0 < t) (dir : 0 ≤ S.E.head.lab (θ 1))
    (fee : S.E.GridFee θ) (budget : S.policy g.all)
    (base : S.OK c.base)
    (apart : apartFrom S.s c.base.box.use g.all) :
    S.book.Runs c.board := by
  have y := p.travel h a tag t0 dir fee budget (okL base) apart
  exact tighten y.1 (fun _ => y.2 _ base)

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
