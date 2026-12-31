module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.TwillLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.EntrySunrise
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Written
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Coverage
import OAI.NumberTheory.Langlands.LatticeModifications.Stocks
import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Rigid

/-!
# Sewing

We adapt the reheating argument of `EntrySunrise` (common `Written`
criterion for coupons) and the legacy sewing of `Patchwork.Mount.Fabric`.
The two Deck stations are full Age stations. No exemption of axes
is needed due to exact plain-word gear identification.

-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

noncomputable section

open Supply Vacuum Dust Emission Filter

variable {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K] {T : Theme I}

namespace Shears

/-! ## Restricting ingredients -/

section
variable {N : Ac.{0}} [Tensor N]
variable {F : Face} {K₀ L : Kit} {A : Tokens} {m : Marker}
variable {R ε δ η : ℝ} (k : K₀ ≤ L)
include k

private lemma box (h : Box F K₀ R A) : Box F L R A :=
  { h with valid := h.valid.trans k.1 }

private lemma test (h : TestWord F K₀ R A m) : TestWord F L R A m :=
  ⟨box k h.toBox, (Kit.marked_iff k h.valid).mp h.marked, h.slots⟩

private lemma before {B} (h : Box F K₀ R B) (g : TestWord F K₀ R A m) :
    K₀.Before B m.word → L.Before B m.word :=
  (Kit.before_iff k h.valid (g.marked.subset.trans g.valid)).mp

private lemma fits (h : TestWord F K₀ R A m) {b : Bank} (g : b.Fits K₀ A m) :
    b.Fits L A m :=
  ⟨g.1, g.2.1, (Kit.before_iff k (g.2.1.trans h.valid) (h.marked.subset.trans h.valid)).mp g.2.2⟩

private lemma checks {b : Book N Token} {s c v r} (h : Checks L F s b c v R ε δ η r) :
    Checks K₀ F s b c v R ε δ η r where
  rank a := h.rank (test k a)
  insert a b d e := h.insert (test k a) (box k b) d (before k b a e)
  trim a b d e := h.trim (test k a) (test k b) d (before k b.toBox a e)
  bank a g p d ne j f e := h.bank (box k a) (test k g) p d ne j (fits k g f)
    ((Kit.before_iff k a.valid (f.2.1.trans g.valid)).mp e)
  ratio g ne j f := h.ratio (test k g) ne j (fits k g f)

end

private lemma restrict_positive {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {K₀ L : I → Kit} {F s} {b : ∀ i, Book (N i) Token} {c v}
    (p : Positive U L F s b c v) (k : ∀ᶠ i in U.f, K₀ i ≤ L i) :
    Positive U K₀ F s b c v := by
  refine ⟨p.continuous, ?_⟩
  intro R ε δ e d
  obtain ⟨η, h, n, t⟩ := p.checks R ε δ e d
  exact ⟨η, h, n, (k.and t).mono fun _ hr => checks hr.1 hr.2⟩

private lemma broad {N : Ac.{0}} [Tensor N] {b c : Book N Token} {A B}
    (a : b.Valid A) (d : c.Valid B) (sub : A ⊆ B) (h : Book.Agrees A b c) :
    (b.grade A).Covers (c.grade B) A :=
  Graded.covers_of_focused (Book.grade_focused a) (Book.grade_focused d) sub
    ((Book.grade_spec a).2.trans (h.trans ((Book.grade_spec d).2.symm.mono sub)))

private lemma copy {N : Ac.{0}} [Tensor N] {t : Tray} {b : Book N Badge}
    {R R' : Graded N (Token → ℤ)}
    (w : Written t b R') (c : R.Covers R' t.kit.tokens) :
    Written t b R where
  page a p := (c.obj (.deg a)).trans (w.page a p)
  unit := c.unit.trans w.unit
  mul d a p :=
    (c.mul d.add (.deg (d.left.trans a)) (.deg (d.right.trans a))).trans (w.mul d a p)

private lemma legible {t t' : Tray} {S : Scheme} {d}
    (l : S.Legible d t') (u : t ⊆ t') : S.Legible d t :=
  ⟨l.names.mono u,fun _ m => l.shape _ (u m),fun _ m => l.draft _ (u m),
    fun _ m => l.includes _ (u m)⟩

open Fire

section
variable {t t' : Tray} (s : t ⊆ t') (n : t'.Names)
include s n

private lemma zoom {x} (a : x ∈ t.badges) : t'.zoom x.lane = t.zoom x.lane := by
  obtain ⟨_,h,e⟩ := (Tray.of_badge a).1
  rw [← e,Tray.zoom,Tray.zoom,n.lookup (s h),(n.mono s).lookup h]

private lemma lag {x y} (a : x ∈ t.badges) (b : y ∈ t.badges) :
    t.lags x y → t'.lags x y := by
  rw [Tray.lags,Tray.lags,zoom s n a,zoom s n b]
  exact id

private lemma restrict_sorted {r : RateCard} (h : r.Sorted t') : r.Sorted t :=
  fun _ a _ b e g => h _ (Tray.badges_mono s a) _ (Tray.badges_mono s b) e (lag s n a b g)

private lemma restrict_ashes {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {b : ∀ i, Book (N i) Badge} {F d r c}
    (h : Ashes U (t'.shelf F) d r c b) :
    Ashes U (t.shelf F) d r c b := by
  intro z P A Y k
  refine h _ _ _ { k with
    sub := fun u => (k.sub u).trans (Tray.badges_mono s)
    lag := ?_ }
  intro j y hy
  obtain ⟨x,hx,e,g⟩ := k.lag j y hy
  have f : Cube.Step ⊥ (fun i => decide (i = j)) j :=
    ⟨rfl,by simp,fun _ ne => (decide_eq_false ne).symm⟩
  exact ⟨x,hx,e,lag s n (k.sub _ ((k.step _ _ _ f).right hy)) (k.sub _ hx) g⟩

end

variable {p : Shears U} {x : Years K T} {m n : T.Records} {W : Rolls x}
  {F : Face} {r : I → RateCard} {vol : (Col → ℝ) → ℝ} {D : Deck U}

open PIT Emission.Years in
private lemma reheat [GapKit] [BareRunLaw] {δ} {q : x.Buttons}
    (ne : F.Nonempty) (d : m.decks D F) (sound : ∀ᶠ i in U.f, (m i).Sound)
    (eqp : x.Equipped U q) (bright : x.Bright U m F)
    (yawn : ∀ᶠ i in U.f, (x i).Open (m i) (q i))
    (sync : ∀ᶠ i in U.f, Scale.Match F (D.kit i) (r i).scale (m.scale i))
    (sorted : ∀ᶠ i in U.f, (r i).Sorted (D.tray i))
    (wr : ∀ᶠ i in U.f, Written (D.tray i) (W i).b ((x i).gear (m i)))
    (ash : x.Cinders U D F m δ W r) :
    x.Age U q (fun _ => δ) D F m := by
  have lp := eqp.lamp
  have aboard : Aboard (m.station U F) (x.lamp m) := {
    toAdjusted := Theme.Records.adjusted d
    furnished i := (lp i).toFurnished
    bound := ⟨_,.of_forall fun i => (lp i).unit.le⟩
    positive := bright
    full i := (lp i).toFull
  }
  refine ⟨eqp,ne,d,sound,bright,?_⟩
  intro w ray
  constructor
  · refine ⟨ray.nonneg,ray.supports,one_smul ℚ w,?_⟩
    exact funext fun _ => one_smul ℚ w
  intro E _ k _ t pos q slice
  obtain ⟨Y,radii,setup,runs⟩ := slice
  obtain ⟨f,u,_,v⟩ := runs (fun _ => ())
  have z : ∀ᶠ i in U.f,
      CashWind ((x.machine m).R i) (x i).bench.rank (count (k i) t)
        (fun j => Y j i) (Forge.mixer f i) := by
    filter_upwards [v,yawn] with i g y
    obtain ⟨_,mix,mul⟩ := g
    refine ⟨_,mix,fun j => ButtonPass.wreath_cash (mul j)
      (u:=mesh (k i) • w) ?_⟩
    rintro B b ⟨chip,_,allowed⟩
    exact ⟨chip.steps rfl,y B chip.legal (chip.steps rfl) b allowed,chip.width⟩
  have ks := DayCash.ks (s := m.station U F) (p := x.lamp m) (d := D)
    (b := fun i => (W i).b) (r := r) lp d.valid d.kit.symm sync sorted wr
    ash ray (by simp [axis,Qty.height,Nat.mul_comm]) pos setup z
  refine ⟨Y,radii,setup.usage.toAllowed,
    ⟨setup.usage.spare.roleSpare,setup.usage.regular⟩,
    fun j => Op.ofStep (f j),?_,BareRunLaw.pay (v:=x.viewer m) aboard lp setup ?_ ks⟩
  · filter_upwards [u] with _ e _ _ g
    obtain ⟨_,a⟩ := e _ _ g
    exact ⟨_,a _ rfl⟩
  · exact fun j => z.mono (fun _ ⟨_,_,s⟩ => (s j).steps.plain)

private lemma Poster.sync (v : Poster U m r) :
    ∀ᶠ i in U.f, ∀ j : Marker, j.word ⊆ (m.kit i).tokens →
      (r i).scale.unit j = (m.scale i).unit j := by
  filter_upwards [v] with i vi j s
  refine Finset.prod_congr rfl fun t ht => (vi t (s ht) ?_).symm
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨_,_,rfl⟩

namespace Stitch

variable (s : p.Stitch x m n W F r vol)
include s

private lemma pair_legible :
    ∀ᶠ i in U.f, p.scheme.Legible (p.draft i) (p.pair.tray i) :=
  (p.choir s.tempo).legible

private lemma pair_valid :
    ∀ᶠ i in U.f, ((p.sew x m W).b i).Valid (p.pair.kit i).tokens := by
  filter_upwards [s.pair_legible,s.valid] with _ l v
  exact l.valid v

private lemma fitted : ∀ᶠ i in U.f, (p.sew x m W).Fits i := by
  filter_upwards [s.records,s.old,s.pair_legible,s.pair_valid] with i records old l v
  obtain ⟨b,g,y,e⟩ := old
  have a : (m i).tray ⊆ p.pair.tray i := records.1.subset.trans (Deck.tray_mono p.sub i)
  have u := Tray.tokens_mono a
  have o : ∀ q ∈ (m i).tray, p.scheme.lit q.name = false := by
    rw [records.1]
    intro q h
    obtain ⟨_,h,rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_singleton.mp h]
    exact p.lit_a
  refine ⟨u,e.trans ?_,fun j => broad (v.mono j) v j (.refl ..)⟩
  exact Patchwork.rigid (Book.grade_focused y) (Book.grade_focused (v.mono u))
    (broad y (v.mono u) (Finset.Subset.refl _) (g.symm.trans ((legible l a).agrees o _)))

variable [GapKit] [BareRunLaw]

private lemma roll {k : T.Records}
    (sub : D ⊆ p.pair) (ne : D.Nonempty)
    (tray : k.roster =ᶠ[U.f] D.tray) (sound : ∀ᶠ i in U.f, (k i).Sound) (poster : Poster U k r) :
    p.Roll x m W F r vol D k := by
  have v := p.valid s.tempo
  have d : k.decks D F :=
    ⟨v.sub sub,ne,fun _ h => p.covers s.sub _ (sub h),tray⟩
  have u : ∀ᶠ i in U.f, (k i).tray ⊆ p.pair.tray i :=
    tray.mono fun i h => h.subset.trans (Deck.tray_mono sub i)
  have valid := (u.and s.pair_valid).mono fun _ h => h.2.mono (Tray.tokens_mono h.1)
  have gear := (u.and s.fitted).mono fun i h =>
    (p.sew x m W).fits (n := k i) h.2 (Tray.tokens_mono h.1)
  have sync : ∀ᶠ i in U.f, Scale.Match F (k.kit i) (r i).scale (k.scale i) :=
    poster.sync.mono fun _ f j _ _ => f j
  have positive : Positive U k.kit F k.scale ((p.sew x m W).y.machine k).book
      (fun i => (x i).lamp.cost) vol := by
    have le : ∀ᶠ i in U.f, D.kit i ≤ p.pair.kit i :=
      .of_forall (Deck.kit_mono v sub)
    apply (restrict_positive s.positive le).clone
    filter_upwards [d.kit,sync,gear,valid] with i ki f e a
    refine ⟨ki.symm,f,?_⟩
    change Book.Agrees _ (((p.sew x m W).y i).gear (k i)).book _
    rw [e]
    exact (Book.grade_spec a).2
  have wr : ∀ᶠ i in U.f, Written (k i).tray (W i).b (((p.sew x m W).y i).gear (k i)) := by
    filter_upwards [s.pair_legible,s.valid,s.flat,s.fitted,u,gear] with i l y f b a e
    rw [e]
    have t := Tray.tokens_mono a
    exact copy ((l.written y f).restrict t) (b.broad t)
  refine ⟨?_,poster,(s.pair_legible.and u).mono (fun _ h => legible h.1 h.2),
    valid,wr,gear,positive⟩
  obtain ⟨_,eqp⟩ := s.equipped
  refine reheat (x := (p.sew x m W).y) (W := W) (r := r) s.nonempty d sound
    ((p.sew x m W).equipped eqp s.spigot s.fitted) ⟨_,positive⟩ ?_ ?_ ?_ ?_ ?_
  · exact .of_forall fun _ _ _ _ _ => Patchwork.rota_open _ _ _ _
  · exact (d.kit.and sync).mono fun _ h => h.1 ▸ h.2
  · exact s.sorted.mono fun i => restrict_sorted (Deck.tray_mono sub i) (v.tray_names i)
  · exact (tray.and wr).mono fun _ h => h.1 ▸ h.2
  · have epoch : D.epoch = p.pair.epoch := by
      rw [p.epoch s.tempo, Deck.epoch,p.tempo _ (sub (d.valid.first_mem ne))]
    filter_upwards [s.ashes] with i a
    rw [epoch]
    exact restrict_ashes (Deck.tray_mono sub i) (v.tray_names i) a

private lemma weal : p.Weal x m n W F r vol := by
  have a := s.roll p.sub (Finset.singleton_nonempty _)
    (s.records.mono fun _ h => h.1) (s.records.mono fun _ h => h.2.2.1) s.left
  have b := s.roll (Finset.Subset.refl _) p.nonempty
    (s.records.mono fun _ h => h.2.1) (s.records.mono fun _ h => h.2.2.2.1) s.right
  have mark : m.mark F =ᶠ[U.f] n.mark F := p.same_mark a.age.decks b.age.decks
  have eq : ∀ᶠ i in U.f, ∀ j : Marker, j.word ⊆ (m.kit i).tokens →
      (m.scale i).unit j = (n.scale i).unit j := by
    filter_upwards [s.left.sync,s.right.sync,a.age.decks.kit_le b.age.decks p.sub] with _ l t u j w
    exact (l j w).symm.trans (t j (w.trans u.1))
  refine ⟨s.tempo,s.sub,a,b,⟨Finset.Subset.refl _,rfl,
    s.records.mono (fun _ h => h.2.2.2.2),one_pos,?_⟩,mark,?_⟩
  · intro j hj
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hj,eq] with _ h e
    rw [e _ h.2, div_self (Scale.unit_pos ..).ne']
  · filter_upwards [mark,a.age.decks.finalMarker.valid,eq] with i mi h e
    rw [← mi]
    exact Scale.payment_of_unit (e _ h.2)

end Stitch
end Shears

public theorem TwillLaw.bind [Fire.GapKit] [BareRunLaw] : TwillLaw where
  weal s := s.weal

end
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
