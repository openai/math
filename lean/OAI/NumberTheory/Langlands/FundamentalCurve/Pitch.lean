module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tutti
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.MaskRoot

import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings.Matches.MatchesGates
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.UnaryRestrict

/-! Stamp. Mask packs from sharp gates. -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Sites Forms Shadow TopologicalSpace PrimeSpectrum

variable {k : Type} [Field k] {G : Ground} {A : Arena G} {W : Type} {P : Pool W}

namespace Shadow.Stage
variable {M : Type} {m : M → Model k P} {B : Stage m}

/-- A chart observable lives on any word containing its background. Move
a witnessing word away from the spectators. -/
theorem tighten {I x} (h : B.values x ∈ B.bg I) : x ∈ B.word I := by
  classical
  refine ⟨h, fun a J y hy => ?_⟩
  obtain ⟨q,g⟩ := B.row_avoiding J (Pool.finite_small J)
  obtain ⟨r,e,f⟩ := Place.extend_of_disjoint (s := (I : Set P.I))
    ⟨⟨_, Subtype.val_injective⟩,fun _ => rfl⟩ q
    (fun i j t => g j ((show i.val = q j from t) ▸ hy.sub i.property))
  have stay : B.rowMap r x = x := by
    apply Chart.ext
    intro a
    rw [B.read_rowMap]
    exact ((m a).move_congr (q := 1) (B.valid h a) (fun i hi => e ⟨i,hi⟩)).trans
      ((m a).move_one _)

  obtain ⟨K,u⟩ := x.cover
  let S := K.map r.emb
  have v : x ∈ B.word S := stay ▸ B.rowMap_mem u r
  refine Obs.accept v a (S ∪ J) y ⟨Finset.subset_union_left,
    (m a).mono Finset.subset_union_right hy.supp, ?_⟩
  intro i hi T z hz overlap
  by_cases hJ : i ∈ J
  · have hI : i ∈ I := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      by_cases hj : j ∈ I
      · exact (show r.emb j = j from e ⟨_,hj⟩).symm ▸ hj
      · exact (g j ((show r.emb j = q j from f j hj) ▸ hJ)).elim
    exact hy.seed i hI _ _ hz fun t ht ht' =>
      overlap t ht (Finset.subset_union_right ht')
  · apply (m a).commute ((B.color i).valid hz).2.2 hy.supp
    exact Finset.disjoint_left.mpr fun t ht ht' =>
      hJ ((overlap t ht (Finset.subset_union_right ht')) ▸ ht')

end Shadow.Stage

namespace Forms.Desk
variable {X : Desk k}

theorem Background.tighten (h : X.Background) {I x} (s : X.strict x)
    (mem : X.act x ∈ X.D.onWord I) : x ∈ X.B.word I := by
  classical
  obtain ⟨f,hf,e⟩ := h.fromStrict mem s
  obtain ⟨J,w⟩ := Stage.Chart.cover x
  apply Stage.tighten
  have eq := h.inj (I := I ∪ J) (X.B.mono Finset.subset_union_left hf)
    (X.B.mono Finset.subset_union_right (Stage.Obs.bg w)) e
  exact eq ▸ hf

theorem Background.root [X.s.Play X.D] (h : X.Background) (s : ∀ x, X.strict x)
    (c : X.D.CompleteWord X.s) : X.B.MaskRoot X.a X.s where
  faithful := h.inj
  rat x := (s x).rat
  clear _ _ hw hy := h.fromStrict hw hy.strict
  complete I C a mem ht ca := by
    obtain ⟨z,m,t,-,hl⟩ := c I C (fun n => X.act (a n))
      (fun n => ⟨Stage.Obs.supp (mem n) _, s _,ht n⟩) ca
    obtain ⟨y,rfl,_⟩ := h.closed a m t.rat (fun n => ⟨mem n,s _⟩) hl
    exact ⟨_, h.tighten (s y) m,hl⟩

private theorem chorded_of_masks [HaveComponent k]
    (ms : X.B.HasMasks (fun a => X.s.height (X.act a)))
    {M : Markings X.B.stack} {b : Prop} (e : X.d = (M.native b).dec X.B.origin)
    {g : ℕ → X.R} (a : M.Matches X.B.origin g) (cop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    X.Chorded := by
  obtain ⟨c,k,rfl⟩ := ms g fun _ _ n => by
    obtain ⟨u,v,t⟩ := cop n
    exact ⟨u,v,by rw [mul_comm _ u, mul_comm _ v]; exact t⟩
  have chart : RowChart X.B.recordChart.step :=
    ⟨fun _ => ⟨Record.Chart.toChart _⟩,
      fun f g => .trans _ _ _ (.symm _ _ (Record.Chart.connected f)) (Record.Chart.connected g)⟩
  have ok : c.component ∈ M.approvals.approved X.B.origin := by
    refine a.approved chart.reaches (chart.descends_iff.mpr fun r => ?_)
    have m := a.map (X.B.recordChart.step r)
    change Component.map (baseMap (X.B.recordChart.step r)).unop c.component = _
    rw [X.B.recordChart.base_step] at m ⊢
    rw [Clock.map_component]
    exact (k.row r (a.dvd_pow m) (m.dvd_pow a)).component.symm
  intro I
  obtain ⟨c',t,_,u⟩ := k.fresh I
  rw [e]
  refine ⟨c'.mask, (M.approvals.trusted_iff ..).mpr ⟨c',rfl,?_⟩,
    fun a w C ha _ => u a w C ha⟩
  rw [← t.component]
  exact ok

end Forms.Desk

theorem Scores.Accent.unit_off {d : Model k P} {s : Scores A d.R}
    [s.Play d] {K x} (a : s.Accent K x) (st : s.Strict x)
    {p} (n : p ∉ A.inc '' (K : Set G.Pt)) : IsUnit (s.tan p x) := by
  obtain ⟨g,rfl,w⟩ := a
  exact (s.strictAt_inv_iff (st.strictAt p)).mp ⟨(s.unit g).rat st.rat, w.2.2 p n⟩

namespace Forms.Desk

structure Coupons (X : Desk k) : Prop where
  complete : X.D.CompleteWord X.s
  bound : X.D.SliceBound X.s
  coin : X.D.HasCoin X.s
  reshuffle : X.D.Reshuffle X.s

variable {X : Desk k}

variable [X.A.Top]

theorem Studio.coprime (h : X.Studio) (l : X.B.Localizes X.a X.s)
    {K L : Compacts X.G.Pt} {x y : X.R} (d : Disjoint (K : Set X.G.Pt) L)
    (a : X.s.Accent K (X.act x)) (b : X.s.Accent L (X.act y)) : IsCoprime x y := by
  have := h.play
  have := h.pencils
  let f : Bool → X.R := fun i => if i then x else y
  obtain ⟨z,m,t⟩ := h.diffuse.pencil l.strict f
  have u : IsUnit z := by
    refine l.isUnit fun p => t p ?_
    by_cases r : p ∈ X.A.inc '' (K : Set X.G.Pt)
    · refine LeftCover.of_unit _ (i := false) (b.unit_off (l.strict _) ?_)
      obtain ⟨q,mq,rfl⟩ := r
      rintro ⟨q',mq',e⟩
      exact Set.disjoint_left.mp d mq ((X.A.inc_injective e) ▸ mq')
    · exact LeftCover.of_unit _ (i := true) (a.unit_off (l.strict _) r)
  apply (Ideal.isCoprime_span_singleton_iff ..).mp
  rw [Ideal.isCoprime_iff_sup_eq]
  refine Ideal.eq_top_of_isUnit_mem _ ?_ u
  refine (Ideal.span_le.mpr ?_) m
  rintro _ ⟨(_|_),rfl⟩
  · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))


theorem Studio.chorded [HaveComponent k] (h : X.Studio)
    (root : Stage.MaskRootAPI) (l : X.B.Localizes X.a X.s) (coupons : X.Coupons)
    {M : Markings X.B.stack} {b : Prop} (e : X.d = (M.native b).dec X.B.origin)
    (K : ℕ → Compacts X.G.Pt) (disj : Pairwise (fun i j => Disjoint (K i : Set X.G.Pt) (K j)))
    (sound : ∀ i, ∃ g, (M i).on X.B.origin = basicOpen g ∧ X.s.Accent (K i) (X.act g)) :
    X.Chorded := by
  have := h.play
  choose g m a using sound
  exact chorded_of_masks (root (h.background.root l.strict coupons.complete) coupons.complete
    coupons.bound coupons.coin coupons.reshuffle) e (g := g) (fun i => (m i).symm)
    (fun _ _ n => h.coprime l (disj n) (a _) (a _))

end Forms.Desk

namespace Tower
open Standard Shape Canvas

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
  [T.high.ExtraScores] [T.low.ExtraScores]
  [T.high.score.Gates B.model] [T.low.score.Gates B.model]
  [HaveComponent B.k]

theorem first_chord (h : Matched T.prelude) (key : T.ProperKey)
    (root : Stage.MaskRootAPI) (i : Standard.Shape) (whole : ∀ S, i = .right S → S = Cof.all)
    (st : (T.zones.desk h.songbook i).Studio)
    (coupons : (T.zones.desk h.songbook i).Coupons) :
    (T.zones.desk h.songbook i).Chorded := by
  let X := T.zones.desk h.songbook
  suffices (X i).A.Top ∧
      (X i).B.Localizes (X i).a (X i).s ∧
      ∃ (K : Oct → Compacts (X i).G.Pt) (f : (X i).G.Pt → Oct),
        (∀ v x, x ∈ K v → f x = v) ∧
        ∀ v, ∃ g, (part T.prelude i v).on (X i).B.origin = basicOpen g ∧
          (X i).s.Accent (K v) ((X i).act g) by
    obtain ⟨t,l,K,f,s,a⟩ := this
    exact st.chorded root l coupons (M := partMarks T.prelude i) (b := i.casing) rfl
      (fun n => K (i.fret (i.scale n)))
      (fun m n r => Set.disjoint_left.mpr fun x u v =>
        r (i.scale.injective (i.fret.injective ((s _ _ u).symm.trans (s _ _ v)))))
      (fun n => a (i.fret (i.scale n)))
  cases i with
  | left =>
    have : Scores.Play T.high.game.model T.high.score := Level.CoreScores.play (L := T.high)
    have : Scores.Gates T.high.game.model T.high.score :=
      inferInstanceAs (Scores.Gates B.model T.high.score)
    exact ⟨inferInstanceAs T.high.arena.Top, T.high.operators.single_localizes,
      T.high.key, Level.CompactPt.label, fun _ _ r => r, T.sound_left⟩
  | mid S =>
    exact ⟨inferInstanceAs (T.high.innerRegion S).arena.Top, T.inner_localizes S,
      T.midKey S, fun x => x.val.label, fun _ _ r => r, fun v => T.sound_mid S v key⟩
  | right S =>
    obtain rfl := whole S rfl
    exact ⟨inferInstanceAs T.low.finitePlaces.arena.Top, T.low_localizes,
      T.lowKey, fun x => x.val.label, fun _ _ r => r, fun v => T.sound_right _ v key⟩

end Tower

open _root_.CategoryTheory

namespace Forms.Desk

theorem Chorded.relay {X Y : Desk k} (h : X.Chorded) {f : X.R ⟶ Y.R} (t : X.d.Hom Y.d f)
    (lift : ∀ I, ∃ (g : Y.R) (C : ℝ) (J : _), IsUnit g ∧ 0 ≤ C ∧
      ∀ y ∈ Y.B.word I, Y.strict y →
        ∃ x ∈ X.B.word J, X.strict x ∧ f x = g * y ∧
          X.s.height (X.act x) ≤ C + Y.s.height (Y.act y)) :
    Y.Chorded := by
  intro I
  obtain ⟨_,C,J,⟨g,rfl⟩,c,r⟩ := lift I
  obtain ⟨m,tr,p⟩ := h J
  refine ⟨_, t.trusted tr, fun a w D mem st one ht =>
    ⟨one, fun s l dis sum => ?_⟩⟩
  choose x xm xs xe xh using fun n => r _ (mem n) (st n)
  obtain ⟨y,q⟩ := ((p x w (C+D) xm xs one (fun n =>
    (xh n).trans (by rw [add_mul]; exact add_le_add (le_mul_of_one_le_right c (one n)) (ht n))
  )).map f.hom.toRingHom).2 s l dis sum
  refine ⟨y * ↑(g⁻¹), fun n => ?_⟩
  rw [← mul_assoc,q,mul_assoc]
  congr 1
  cases l n
  · exact zero_mul _
  · change f (x _) * _ = _
    rw [xe,mul_comm (g: Y.R),mul_assoc,Units.mul_inv,mul_one]; rfl

end Forms.Desk

namespace Standard.StageData

theorem Good.relay {d : Model k P} {E : Nat.Primes → Type} {D : StageData E A d}
    {R : G.Region} [(D.sc.restrict R).Gates d]
    (h : D.Good) (c : D.circles.Total R)
    (S : Retained) (fin : (Set.univ \ S).Finite) (I) :
    ∃ (g : (D.stage S).Chart) (C : ℝ) (J : _), IsUnit g ∧ 0 ≤ C ∧
      ∀ y ∈ (D.stage S).word I, (D.sc.restrict R).Strict (D.read S y) →
        ∃ x ∈ D.complete.word J, (D.sc.restrict R).Strict (D.read _ x) ∧
          D.del (Set.subset_univ _) x = g * y ∧
          D.sc.height (D.read _ x) ≤ C + D.sc.height (D.read S y) := by
  classical
  have i := Set.subset_univ S
  obtain ⟨a,e⟩ := h.door c fin
  obtain ⟨u,b,k⟩ := e.inv
  let g := D.del i a
  have r := (D.ok S g).rat
  obtain ⟨J,m⟩ := g.cover
  refine ⟨g,_,J ∪ I,h.isUnit ((D.del_read i _).trans b) k,D.sc.height_nonneg r,fun y ym ys => ?_⟩
  have pos : ∀ p ∈ Set.univ \ S, ∃ δ : ℝ, 0 < δ ∧ ∀ q, D.circles.over p q →
      ↑δ ≤ D.sc.depth q (D.read S (g*y)) := by
    intro p hp
    obtain ⟨δ,t,d⟩ := e.pos p hp
    refine ⟨δ,t, fun q hq => ?_⟩
    rw [map_mul]
    apply le_trans _ (D.sc.mul.depth q r ys.rat)
    rw [show D.read S g = _ from D.del_read i a]
    obtain ⟨z,rfl⟩ := c.lift hq
    exact (d _ hq).trans (le_add_of_nonneg_right (ys.ok z))
  obtain ⟨x,xm,xe⟩ := h.ascend i (w := J ∪ I)
    (mul_mem ((D.stage S).word_mono Finset.subset_union_left m)
      ((D.stage S).word_mono Finset.subset_union_right ym)) pos
  refine ⟨_,xm,strict c _,xe,?_⟩
  rw [← D.del_read i, xe,map_mul]
  exact D.sc.mul.height r ys.rat

end Standard.StageData

namespace Standard.Canvas
open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape
variable {C : Canvas k} (U : Deco.Family C.span.total)

theorem paint_hom {i j : Timed} (f : i ⟶ j) (p) :
    (C.paint U j.obj).Hom (C.paint U i.obj)
      (CommAlgCat.ofHom ((C.sub ((vertical C.K).lift f)).map p)) := by
  have h := U.hom (Pseudo.arr f (C.land f p) :
    (C.span.incl i).obj (C.chart i) ⟶ (C.span.incl j).obj (C.chart j))
  unfold land at h
  erw [Pseudo.arr_base,DisplayMap.base_map,Record.TransportOne.base_sub] at h
  exact h

theorem paint_del (S) :
    (C.paint U (right Cof.all)).Hom (C.paint U (right S))
      (CommAlgCat.ofHom (C.X.del (Set.subset_univ _))) := by
  have i := Set.subset_univ S.val
  have h : ∀ p, (C.paint U (right Cof.all)).Hom (C.paint U (right S))
      (CommAlgCat.ofHom ((C.X.move i 1).map p)) :=
    paint_hom U (i := ⟨right S⟩) (j := ⟨right Cof.all⟩) ⟨⟨i⟩,1⟩
  have e : C.X.move i 1 = C.X.delete i :=
    congrArg (C.X.delete i).trans (C.X.turn_zero _)
  rw [e] at h
  exact h (C.X.canonical i)


theorem Zones.chorded_right (Z : C.Zones) (good : C.X.Good) (c : C.X.circles.Total Z.standard)
    [(C.X.sc.restrict Z.standard).Gates C.d] (h : (Z.desk U (right Cof.all)).Chorded)
    (S) : (Z.desk U (right S)).Chorded :=
  h.relay (paint_del U S) (good.relay c S.val (S.property.subset (fun _ a => a.2)))

end Standard.Canvas

namespace Tower
open Standard Shape Canvas

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
  [T.high.ExtraScores] [T.low.ExtraScores]
  [T.high.score.Gates B.model] [T.low.score.Gates B.model]
  [HaveComponent B.k]

theorem chorded (h : Matched T.prelude) (key : T.ProperKey)
    (root : Stage.MaskRootAPI) (st : ∀ i, (T.zones.desk h.songbook i).Studio)
    (coupons : ∀ i, (T.zones.desk h.songbook i).Coupons) (i) :
    (T.zones.desk h.songbook i).Chorded := by
  have whole := fun i w => T.first_chord h key root i w (st i) (coupons i)
  cases i with
  | left => exact whole _ (by rintro _ ⟨⟩)
  | mid => exact whole _ (by rintro _ ⟨⟩)
  | right S =>
    have : (T.canvas.X.sc.restrict T.zones.standard).Gates T.canvas.d :=
      inferInstanceAs (Scores.Gates B.model T.lowScore)
    exact T.zones.chorded_right _ Fabric.good T.low.finite_total (whole _ (by rintro _ ⟨⟩; rfl)) S

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
