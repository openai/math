module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.FullTestSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Law
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word.Pair
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Pulse
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastPrice

/-!
# Vacuum isomorphisms from switches (adapted from Upper.Boot)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Cube DG

structure Boot (p q : S.Packet) (f : MX M p.val.box q.val.box) : Prop where
  go : S.book.Go false p.val q.val f
  iso : IsIso (S.test.gen.map (S.book.arrow p q f))
  whisk_iso {x} (a : Compatible x p) (b : Compatible x q) :
    IsIso (S.test.gen.map (whisk a b (S.book.arrow p q f)))

variable {p q r : S.Packet}
@[implicit_reducible]
def whiskIso {p q r : S.Packet} (a : Compatible p q) (b : Compatible p r)
    (u : q ≅ r) : pair a ≅ pair b where
  hom := whisk a b u.hom
  inv := whisk b a u.inv
  hom_inv_id := by rw [← whisk_comp, Iso.hom_inv_id, whisk_id]
  inv_hom_id := by rw [← whisk_comp, Iso.inv_hom_id, whisk_id]

namespace Boot
variable {f : MX M p.val.box q.val.box} {g : MX M q.val.box r.val.box}

lemma congr (h : Boot p q f) {f'} (w : f.Same S.U f') : Boot p q f' where
  go := h.go.congr w
  iso := (S.book.arrow_congr p q w) ▸ h.iso
  whisk_iso a b := (S.book.arrow_congr p q w) ▸ h.whisk_iso a b

lemma ofIso (s : S.book.Go false p.val q.val f) (u : p ≅ q)
    (h : S.book.arrow p q f = u.hom) : Boot p q f where
  go := s
  iso := by rw [h]; infer_instance
  whisk_iso a b := by
    rw [h]
    rw [show whisk a b u.hom = (whiskIso a b u).hom from rfl]
    infer_instance

lemma seq (h : Boot p q f) (k : Boot q r g)
    (d : ∀ x, Compatible x p → Compatible x r → Compatible x q) :
    Boot p r (f.seq g) where
  go := .seq q.ok h.go k.go
  iso := by
    rw [← S.book.arrow_comp (q := q) h.go k.go, Functor.map_comp]
    have := h.iso; have := k.iso
    infer_instance
  whisk_iso {x} a b := by
    rw [← S.book.arrow_comp (q := q) h.go k.go, whisk_comp _ (d x a b), Functor.map_comp]
    have := h.whisk_iso a (d x a b); have := k.whisk_iso (d x a b) b
    infer_instance

end Boot

lemma boot [RoofLaw] {X : Board M Idle 1} (r : S.book.Runs X)
    (h : S.book.Tile X) :
    Boot (r.cube.obj ⊥) (r.cube.obj ⊤) (X.map bot_le) where
  go := r.go _
  iso := S.test.unit_of_null_cube r.cube (S.test.null_of_rel ⟨_,_,_,h,rfl⟩) (hom (le_top (a := ⊥)))
  whisk_iso {x} a b := by
    have d v : Compatible x (r.cube.obj v) := by
      rcases Upper.vbit v with rfl|rfl
      · exact a
      · exact b
    refine S.test.unit_of_null_cube (acted _ d) (S.test.null_of_rel ?_) (hom (le_top (a := ⊥)))
    rw [← r.cube_wl d]
    exact ⟨_,_,_,h.wl r x.ok,rfl⟩

namespace Word

variable [RoofLaw] (b : S.E.Basic) (a : S.Ideal)

include b in
lemma pulse (x : S.Word) (g : Pulse M x.text) (z : x.tag.width = 0) (h : S.E.Switch x.tag g) :
    Boot (one a) x.pkt (Pulse.shot g) := by
  let l := x.toWord.launcher g
  have c := Upper.candidate (l := l) b (x.toWord.launcher_local g b h)
  have t (v) : (l.convoy.board.obj v).tag.width = 0 := by
    rw [Upper.tag_convoy]
    change level v • x.tag.width = 0
    rw [z,smul_zero]
  have eb : (l.convoy.board.obj ⊥).box.use = tokens (one a) := Upper.use_convoy ..
  have et : (l.convoy.board.obj ⊤).box.use = tokens x.pkt := Upper.use_convoy ..
  have run : S.book.Runs l.convoy.board := by
    refine ⟨fun v => ⟨.ofParcel (S.E.ok_iff.mp (c.ok v)),?_⟩,
      fun {v w} d => go ((t v).trans (t w).symm).le (c.legal d).1, c.runs.comm⟩
    rcases Upper.vbit v with rfl|rfl
    · rw [eb]; exact (ok _).policy
    · rw [et]; exact (ok _).policy
  have cast : S.Cast l.convoy :=
    ⟨fun m s => ⟨_,c.motion m s⟩, c.sound.mono fun _ t k => (t k).1⟩
  have u := boot run (.root run (.inr ⟨_,cast,.inl ⟨rfl,z⟩, rfl⟩))
  have bot : Boot (one a) (run.cube.obj ⊥) (Upper.unitor l ⊥).inv :=
    .ofIso (go (t _).ge (Upper.unitor l ⊥).uses_inv) (rib _ (t _)).symm rfl
  have top : Boot (run.cube.obj ⊤) x.pkt (Upper.unitor l ⊤).hom :=
    .ofIso (rib_go _ ((t _).trans z.symm)) (rib _ ((t _).trans z.symm)) rfl
  refine (bot.seq (u.seq top ?_) ?_).congr ?_
  · exact fun _ _ d => compat a ((apart d).of (.of_forall fun i => (congrFun et i).le))
  · exact fun _ d _ => compat a ((apart d).of (.of_forall fun i => (congrFun eb i).le))
  · change ((Upper.unitor l ⊥).inv.seq ((l.convoy.board.map bot_le).seq
      (Upper.unitor l ⊤).hom)).Same S.U (l.board.map bot_le)
    rw [← Upper.unitor_nat, Rib.inv_hom_seq]

include a
omit [RoofLaw] in
lemma with_word (x y : S.Word) (d : Away S.s x.text y.text) : Compatible x.pkt y.pkt :=
  x.compatible a (y.tokens_pkt.symm ▸ d)

include b in
lemma pair_boot (x y : S.Word) (d : Away S.s x.text y.text)
    (g : Pulse M (together x.text y.text)) (z : (x.tag + y.tag).width = 0)
    (h : S.E.Switch (x.tag + y.tag) g) :
    Boot (one a) (pair (x.with_word a y d)) (toPair g) := by
  obtain ⟨u,t⟩ := x.toWord.unpack_bridge y.toWord d g b
  let p : S.Word := ⟨x.toWord.cat y.toWord d, a.union x.policy y.policy⟩
  let q := pair (x.with_word a y d)
  have f : S.book.Go false p.pkt.val q.val u.f :=
    go le_rfl (u.uses.mono (.of_forall fun _ => bot_le))
  have g' : S.book.Go false q.val p.pkt.val u.g :=
    go le_rfl (u.uses'.mono (.of_forall fun _ => bot_le))
  have w : Boot p.pkt q u.f := .ofIso f (arrowIso f g' u.fg u.gf) rfl
  refine ((p.pulse b a g z h).seq w ?_).congr t
  exact fun _ _ k => compat a ((apart k).of (x.toWord.pairInCat y.toWord d))

end Word

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Zero-width packet transfers (adapted from `PIT.Upper.Retinue` and Gangway)
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube
open Upper (pulseHop soundHop vbit vlt)
open scoped Ac

private lemma commute {n} {c : Convoy M Idle n} (h : S.Cast c) :
    c.board.Comm S.U where
  id v := by
    filter_upwards [h.sound] with i s j
    unfold MX.val MX.id Convoy.board Mat.id
    dsimp only
    congr 1
    funext k
    rw [(s k).id,Ent.wl_id]
  seq d e := by
    filter_upwards [h.sound] with i s j
    unfold MX.seq MX.val Convoy.board
    dsimp only
    rw [Mat.rows_seq_rows]
    congr 1
    funext k
    rw [← (s k).seq j d e, Ent.wl_seq]
    rfl

lemma thin_bot (S : Stock M) : ThinZone (M := M) S.U ⊥ := .of_forall fun _ => Store.tiny_bot _

namespace Vacancy

abbrev Drum (M : Machine I) := ∀ i Y, M.Mask i → EntryCoin M i Y

variable (p : S.Packet) (f : Drum M)

private abbrev piece (i) (k) := (p.val.box i).term k
private abbrev txt (i k) := word (piece p i k)
private abbrev pick (i Y) := Y ∈ Set.range (txt p i)
private abbrev hop (i Y) := pulseHop Y (f i Y)

private def licensed :=
  ∀ Y, (∀ᶠ i in S.U.f, pick p i (Y i)) →
    ∃ y, S.E.Switch {p.val.tag with year := y} (Y := Y) (fun i => f i (Y i))

private lemma obtain_drum (k : Littoral.Press S.w S.v) (z : p.val.tag.width = 0) :
    ∃ f, licensed p f := by
  obtain ⟨f,h⟩ := k _ S.thin_bot
  refine ⟨f, fun Y t =>
    ⟨_,(h Y {p.val.tag with year := fun i => (Y i).width} ⟨⟨(broad p).width (t.mono fun _ ⟨j,e⟩ => ⟨j,e.symm⟩), .of_forall fun _ => rfl⟩,
      (holds p).used.mono ?_⟩ z _ (.of_forall fun _ => rfl)).1⟩⟩
  filter_upwards [t] with i hi
  obtain ⟨j,e⟩ := hi
  rw [← e]
  exact p.val.box.subset_use i j

@[implicit_reducible]
private def wagon : Convoy M Idle 1 where
  fee := p.val.tag
  base := ⟨fun i => ⟨(p.val.box i).idx,fun k => ⟨0,(piece p i k).aux⟩⟩,0⟩
  hop i k := hop f i (txt p i k)

private lemma cast (h : licensed p f) : S.Cast (wagon p f) where
  motion m d := by
    have w : ∀ᶠ i in S.U.f, ∃ Y, pick p i Y ∧ hop f i Y = m i :=
      d.mono fun _ ⟨k,w⟩ => ⟨_,⟨k,rfl⟩,w⟩
    obtain ⟨Y,t⟩ := S.U.eventually_exists.mp w
    obtain ⟨_,a⟩ := h Y (t.mono fun _ => And.left)
    exact ⟨_,a.pulses _ (t.mono fun _ j => j.2.symm)⟩
  sound := .of_forall fun _ _ => soundHop ..

private lemma uses (h : licensed p f) {v w} (d : v ≤ w) :
    ((wagon p f).board.map d).Uses S.U S.w.region := by
  let G := Guard.ofRegion S.w.region
  have g : G.Good S.U := Guard.good_ofRegion _
  have e : ∀ᶠ i in S.U.f, ∀ Y, pick p i Y →
      ∀ j, G.accepts i ((hop f i Y).walk j d) := by
    rcases vlt d with rfl|⟨rfl,rfl⟩
    · filter_upwards [g] with i c Y _ j
      rw [show (hop f i Y).walk j d = _ from (soundHop _ (f i Y)).id ..]
      exact (c.id _).ofEq _
    · rw [S.U.eventually_forall]
      intro Y
      by_cases k : ∀ᶠ i in S.U.f, pick p i (Y i)
      · obtain ⟨_,q⟩ := h Y k
        exact Filter.Eventually.mono q.legal.1 fun _ u _ j => u j () ()
      · exact (Ultrafilter.eventually_not.mpr k).mono fun _ z m => (z m).elim
  change G.OK _ _
  filter_upwards [g,e] with i c s j k l
  rcases eq_or_ne k l with rfl|z
  · rw [Upper.convoy_at]
    exact Guard.accepts_regrade (c.whisk (s _ ⟨k,rfl⟩ j) _) _
  · have w' : (((wagon p f).board.map d).val i j).at k l = 0 := by
      exact Mat.rows_ne _ _ z
    rw [w']
    exact c.zero ..
private abbrev obj (v : Vtx 1) := (wagon p f).board.obj v

private lemma bot_tag : (obj p f ⊥).tag = 0 := by
  change 0 + level (⊥ : Vtx 1) • p.val.tag = 0
  rw [Upper.levelB,zero_smul,add_zero]

private lemma top_tag : (obj p f ⊤).tag = p.val.tag := by
  change 0 + level (⊤ : Vtx 1) • p.val.tag = _
  rw [Upper.levelT,one_smul,zero_add]

private lemma wt (v : Vtx 1) : weight M (obj p f v).box = weight M p.val.box := by
  funext i
  refine Finset.sum_congr rfl fun k _ => ?_
  change (M.bench i).rank ((piece p i k).aux ⊗ₒ tUnit _) = (M.bench i).rank (piece p i k).aux
  simp

private lemma bot_grade (i k) : (((obj p f ⊥).box i).term k).g = 0 := zero_add _

private lemma top_grade (i k) : (((obj p f ⊤).box i).term k).g = deg (txt p i k) := zero_add _

private lemma footprint (v) : In S.s (obj p f v).box.use (tokens p) :=
  .of_forall fun i => Batch.use_subset _ _ fun k => by
    rcases vbit v with rfl|rfl
    · rw [word,bot_grade,undeg_zero]; exact Finset.empty_subset _
    · rw [word,top_grade,undeg_deg]
      exact p.val.box.subset_use i k

private lemma fine (a : S.Ideal) (v) : S.OK (obj p f v) := by
  have u := (holds p).used.mono (footprint p f v)
  refine ⟨⟨⟨?_,u.toAllowed,?_⟩,u, ?_⟩, a.mono (holds p).policy (footprint p f v)⟩
  · rcases vbit v with rfl|rfl
    · rw [bot_tag]; exact .const S.F.supports_zero
    · rw [top_tag]; exact (broad p).approaches
  · filter_upwards [(broad p).term] with i t k
    dsimp only
    rcases vbit v with rfl|rfl
    · rw [word,bot_grade,bot_tag,undeg_zero,Tokens.width_empty]
      exact ⟨deg_empty,le_rfl,le_rfl⟩
    · rw [word,top_grade,top_tag,undeg_deg]
      exact ⟨rfl,(t k).2⟩
  · rw [wt]; exact (broad p).bound

private lemma top_iso (a : S.Ideal) (b : S.E.Basic) :
    Nonempty ((⟨_,fine p f a ⊤⟩ : S.Packet) ≅ p) := by
  refine Slot.bridge (congrArg Entry.width (top_tag p f)) ?_
  filter_upwards [(broad p).term, b.good] with i t g
  exact ⟨_,_,.perm g
    (show PktPerm ((obj p f ⊤).box i) (p.val.box i) from
      ⟨.refl _, fun k => (top_grade p f i k).trans (t k).1, fun _ => tRUnit _⟩)
    (fun _ => g.right _)⟩

end Vacancy

lemma rk_pair {p q : S.Packet} (d : Compatible p q) : rk (pair d) = rk p * rk q :=
  (broad p).rank_mul (broad q)

open Vacancy in
lemma vacancy [RoofLaw] (b : S.E.Basic) (a : S.Ideal) (k : Littoral.Press S.w S.v)
    (p : S.Packet) (z : p.val.tag.width = 0) (y : S.Word) (d : Compatible y.pkt p) :
    Routed (pair d) y := by
  obtain ⟨f,l⟩ := obtain_drum p k z
  have c := Vacancy.cast p f l
  have w (v) : (obj p f v).tag.width = 0 := by
    rcases vbit v with rfl|rfl
    · rw [bot_tag]; rfl
    · rw [top_tag,z]
  have r : S.book.Runs (wagon p f).board :=
    ⟨fine p f a, fun {v v'} g => go ((w v).trans (w v').symm).le (Vacancy.uses _ _ l g), commute c⟩
  have h := boot r (.root r (.inr ⟨_,c,.inl ⟨rfl,z⟩, rfl⟩))
  have e (v) : Compatible y.pkt (r.cube.obj v) :=
    compat a ((apart d).of (footprint p f v))
  obtain ⟨j⟩ := top_iso p f a b
  have i := h.whisk_iso (e ⊥) (e ⊤)
  refine ⟨pair (e ⊥), ⟨?_,?_⟩, ?_, ⟨((@asIso _ _ _ _ _ i) ≪≫
    S.test.gen.mapIso (whiskIso (e ⊤) d j)).symm⟩⟩
  · change y.tag + (obj p f ⊥).tag = y.tag
    rw [bot_tag,add_zero]
  · refine .of_forall fun i k => ?_
    change deg (y.text i) + (((obj p f ⊥).box i).term k.2).g = _
    rw [bot_grade,add_zero]
  · rw [rk_pair,rk_pair]
    exact congrArg (_ * ·) (congrArg (Filter.limUnder S.U.f) (Vacancy.wt p f ⊥).symm)

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Compensation and rank calculus
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG

lemma compat₂ (a : S.Ideal) {p q r : S.Packet} (d : Compatible p q)
    (e : Compatible p r) (t : Compatible q r) :
    Compatible p (pair t) :=
  compat a (((apart d).join (apart e)).of (pair_in t))

lemma draw (h : S.Depot) {z} (s : S.F.supports z) {A} (u : S.Used A) :
    ∃ x : S.Word, x.tag.width = z ∧ Away S.s x.text A := by
  obtain ⟨_,r,t⟩ := h A u
  have c := r.cash_still s (0 : Idle)
  exact ⟨⟨⟨_,(r.trial _ c).caster⟩,t _ c⟩, rfl, TestCase.caster_apart (r.start _ c)⟩

lemma draw_lab (h : S.Depot) (z : S.F → ℚ) {A} (u : S.Used A) :
    ∃ x : S.Word, S.test.label x.pkt = z ∧ Away S.s x.text A := by
  classical
  let y := fun i => if hi : i ∈ S.F then z ⟨i,hi⟩ else 0
  obtain ⟨x,e,t⟩ := draw h (show S.F.supports y from fun _ h => dite_eq_right h) u
  exact ⟨x,funext fun i => (congrFun e i).trans (dite_eq_left i.property), t⟩

structure Harbor (S : Stock M) : Prop where
  basic : S.E.Basic
  ideal : S.Ideal
  depot : S.Depot
  press : Littoral.Press S.w S.v

namespace Harbor
variable [RoofLaw] (h : S.Harbor)

lemma kick (y : S.Word) {A} (u : S.Used A) {r} (th : ThinZone S.U r) :
    ∃ x : S.Word, ∃ d : Compatible x.pkt y.pkt, Away S.s x.text A ∧
      x.tag.width = -y.tag.width ∧
      ∃ f, Boot (one h.ideal) (pair d) f ∧ f.Uses S.U (fun i => (r i)ᶜ) := by
  obtain ⟨x,t,g⟩ := draw h.depot y.ok.approaches.supports.neg (u.union y.ok.usage)
  have d := g.of (.right ..)
  refine ⟨_, x.with_word h.ideal y d, g.of (.left ..), t, ?_⟩
  have z : (x.tag + y.tag).width = 0 := by rw [Entry.width_add,t,neg_add_cancel]
  obtain ⟨f,k⟩ := h.press r th
  obtain ⟨b,a⟩ := k _ _ (x.toWord.cat y.toWord d).ok z _ (.of_forall fun _ => rfl)
  exact ⟨_,x.pair_boot h.basic h.ideal y d _ z b,
    x.toWord.toPair_uses y.toWord _ h.basic d a⟩

include h

lemma routed (p : S.Packet) (y : S.Word) (w : Away S.s y.text (tokens p))
    (l : S.test.label p = S.test.label y.pkt) : Routed p y := by
  obtain ⟨x,d,e,t,f,g,_⟩ := h.kick y (holds p).used S.thin_bot
  have py := swap h.ideal (y.compatible h.ideal w)
  have px := swap h.ideal (x.compatible h.ideal e)
  have yp := compat₂ h.ideal (swap h.ideal py) (swap h.ideal d) px
  have eq : p.val.tag.width = y.tag.width := by
    funext i
    by_cases k : i ∈ S.F
    · exact congrFun l ⟨i,k⟩
    rw [(broad p).approaches.supports i k, y.ok.approaches.supports i k]
  have z : (pair px).val.tag.width = 0 := by
    change p.val.tag.width + x.tag.width = 0
    rw [eq,t,add_neg_cancel]
  obtain ⟨q,s,r,⟨i⟩⟩ := vacancy h.basic h.ideal h.press _ z y yp
  rw [rk_pair,rk_pair,y.rank,x.rank,one_mul,mul_one] at r
  have d₁ := swap h.ideal (one_com h.ideal p)
  have d₂ := compat₂ h.ideal px py d
  let j : pair d₁ ≅ p := rib (Rib.right _) (add_zero _)
  let k : pair d₂ ≅ pair yp := Iso.trans
    (rib (Rib.assoc _ _ _) (add_assoc ..)).symm (braid h.ideal (swap h.ideal yp))
  exact ⟨q,s,r,⟨S.test.gen.mapIso j.symm ≪≫ (@asIso _ _ _ _ _ (g.whisk_iso d₁ d₂)) ≪≫
    S.test.gen.mapIso k ≪≫ i⟩⟩

theorem ranked : S.test.Ranked where
  rank_nonneg p := (broad p).nonneg
  realize z r n := by
    obtain ⟨x,e,_⟩ := draw_lab h.depot z .empty
    obtain ⟨q,s,t⟩ := Slot.realize h.basic x r n
    exact ⟨q,(congrArg S.book.lab s.tag).trans e, t⟩
  zero := rk_zero _
  split {p q r} u v k := by
    obtain ⟨x,e,d⟩ := draw_lab h.depot (S.test.label p)
      (((holds p).used.union (holds q).used).union (holds r).used)
    have g := d.of (.left ..)
    exact split h.basic h.ideal (h.routed _ x (g.of (.left ..)) e.symm)
      (h.routed _ x (g.of (.right ..)) (e.trans u).symm)
      (h.routed _ x (d.of (.right ..)) (e.trans v).symm) k

end Harbor
end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
