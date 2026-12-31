module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Audit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Boot
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Ranked
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License
import OAI.NumberTheory.Langlands.Cube.Sign
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.EffTri
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Retinue.Gangway

/-!
# Positive comparison at endpoints

* A comparison by packet arrows inverted in the tester.
* Strengthened: the arrow always reads iso whenever both endpoints in the
  reading (positive) domain, i.e. no need of a reserve.

Here in upper-PIT (economic tester), then specializing to bare stations and
proving the comparisons by vacua from origin packet into gridded box zero.
Used for vertical comparison of testers and horizontal comparison of stations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Taut

open PIT Program Upper _root_.CategoryTheory DG Cube cpx

abbrev rod : (⊥ : Vtx 1) ⟶ ⊤ := hom bot_le

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]

section
variable {D : Type*} [Category* D] {p q : D}

abbrev tip (p q : D) : Bool → D := fun
  | false => p
  | true => q

def direct (f : p ⟶ q) : {x y : Bool} → x ≤ y → (tip p q x ⟶ tip p q y)
  | false, false, _ => 𝟙 _
  | true, true, _ => 𝟙 _
  | false, true, _ => f
  | true, false, h => (by decide : ¬ true ≤ false) h |>.elim

@[implicit_reducible]
def beam (f : p ⟶ q) : Vtx 1 ⥤ D where
  obj v := tip p q (v 0)
  map g := direct f (le g 0)
  map_id v := by change direct (x := v 0) (y := v 0) _ le_rfl = _; cases v 0 <;> rfl
  map_comp {x y z} a b := by
    have i := le a 0
    have j := le b 0
    change direct f (i.trans j) = direct f i ≫ direct f j
    generalize x 0 = u, y 0 = v, z 0 = w at *
    cases u <;> cases v <;> cases w <;> simp [direct] <;> contradiction

end

lemma acyclic (X : Vtx 1 ⥤ C) (h : IsIso (X.map rod)) : Acyclic (tot X) := by
  have i {v w} (f : v ⟶ w) : IsIso (X.map f) := by
    rcases vlt (le f) with rfl|⟨rfl,rfl⟩
    · rw [uniq f (𝟙 _), X.map_id]; infer_instance
    · rwa [uniq f rod]
  have u : IsIso (Functor.whiskerRight (link 0) X) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => i _)
  obtain ⟨_,t⟩ := Cube.tri 0 X
  change (cpx C).triCat.tri _ _ at t
  exact cpx.thick_acyclic.toStable.via_zero (t.iso₁_iff.mp (by infer_instance))

lemma invertible [Balanced C] (X : Vtx 1 ⥤ C) (h : Acyclic (tot X)) :
    IsIso (X.map rod) := by
  classical
  have ul : codim (⊤ : Vtx 1) = 0 := by decide
  have ll : codim (⊥ : Vtx 1) = 1 := by decide
  have arrow : delta X ⊥ ⊤ = X.map rod := by
    have e : Cube.sign (⊥ : Vtx 1) ⊤ = 1 := by
      rw [show ⊥ = face 0 false (⊥ : Vtx 0) by decide,
        show ⊤ = face 0 true (⊥ : Vtx 0) by decide, sign_cross, ite_eq_left rfl, orient_zero]
    rw [delta_le _ bot_le, e, one_smul]
  have src (v) : delta X v ⊥ = 0 :=
    delta_deg _ _ _ (by rcases vbit v with rfl|rfl <;> omega)
  have tgt (v) : delta X ⊤ v = 0 :=
    delta_deg _ _ _ (by omega)
  have lift (v : Vtx 1) (a) (f : a ⟶ X.obj v) (d : ∀ w, f ≫ delta X v w = 0) :
      ∃ b, ∃ g : b ⟶ a, Epi g ∧ ∃ t : b ⟶ X.obj ⊥, t ≫ delta X ⊥ v = g ≫ f := by
    let z : ∀ w, a ⟶ X.obj w := Pi.single v f
    have y : Cycle (tot X) (codim v) a z := by
      refine ⟨fun w e => Pi.single_eq_of_ne (fun j => e (by subst v; rfl)) _, fun w => ?_⟩
      change ∑ u : Vtx 1, z u ≫ delta X u w = 0
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases e : u = v
      · subst u; simpa only [z, Pi.single_eq_same] using d w
      · rw [show z u = 0 from Pi.single_eq_of_ne e _, Limits.zero_comp]
    obtain ⟨b,g,k,t,_,q⟩ := (eff_iff.mp (h _)) a z y
    have p : ∑ u : Vtx 1, t u ≫ delta X u v = g ≫ z v := q v
    refine ⟨b,g,k,t (⊥ : Vtx 1),?_⟩
    rwa [Finset.sum_eq_single_of_mem ⊥ (Finset.mem_univ _) (fun u _ e => by
      obtain rfl := (vbit u).resolve_left e
      rw [tgt,Limits.comp_zero]), show z v = f from Pi.single_eq_same ..] at p
  rw [← arrow]
  have m : Mono (delta X ⊥ ⊤) := by
    refine Preadditive.mono_of_cancel_zero _ (fun {a} f k => ?_)
    obtain ⟨_,g,_,t,e⟩ := lift ⊥ a f fun v => by
      rcases vbit v with rfl|rfl
      · rw [src,Limits.comp_zero]
      · exact k
    rw [← cancel_epi g, ← e, src, Limits.comp_zero, Limits.comp_zero]
  have p : Epi (delta X ⊥ ⊤) := by
    obtain ⟨_,g,_,t,e⟩ := lift ⊤ _ (𝟙 _) (fun _ => by rw [tgt,Limits.comp_zero])
    rw [Category.comp_id] at e
    exact ⟨fun _ _ k => (cancel_epi g).mp (by rw [← e,Category.assoc,Category.assoc,k])⟩
  exact isIso_of_mono_of_epi _

variable {I D ι : Type} {M : Machine I} [AddCommGroup D] {e : Edict M D ι}

abbrev Dom (x : Context M D) (p : e.Packet) := x.domain e e.head p

abbrev look (r : Reader M D) (x : Context M D) {p q : e.Packet} (f : p ⟶ q) :
    r.see e x p ⟶ r.see e x q := r.view e x f

def Conveys (p q : e.Packet) :=
  ∃ f : p ⟶ q, IsIso (e.program.test.gen.map f) ∧
    ∀ {t r}, Audit (Course.full e) e.head t r →
      ∀ x : Moor e t, Dom x.toContext p → Dom x.toContext q → IsIso (look r x.toContext f)

namespace Conveys

variable {p q s : e.Packet}

lemma ofIso (u : p ≅ q) : Conveys p q := by
  refine ⟨u.hom,by infer_instance, fun {_ R} a x i j => ?_⟩
  have d := a.toPermit.proper x
  refine ⟨⟨look _ _ u.inv,?_,?_⟩⟩
  · exact (d.comp _ u.inv i j i).symm.trans (by rw [Iso.hom_inv_id,d.id p i]; rfl)
  · exact (d.comp _ _ j i j).symm.trans (by rw [Iso.inv_hom_id,d.id q j]; rfl)

lemma trans (v : Conveys p q) (w : Conveys q s)
    (h : ∀ x, Dom x p → Dom x s → Dom x q) : Conveys p s := by
  obtain ⟨f,_,vf⟩ := v
  obtain ⟨g,_,wg⟩ := w
  refine ⟨f ≫ g,by rw [Functor.map_comp]; infer_instance,fun {_ R} a x i k => ?_⟩
  have j := h _ i k
  rw [show look R x.toContext (f ≫ g) = look _ _ f ≫ look _ _ g from
    (a.toPermit.proper x).comp _ _ i j k]
  have := vf a x i j
  have := wg a x j k
  infer_instance

lemma tile [RoofLaw] {X : Board M D 1} (r : e.program.Runs X) (w : e.program.Tile X) :
    Conveys (r.cube.obj ⊥) (r.cube.obj ⊤) := by
  refine ⟨_,e.program.test.unit_of_null_cube _ (null (c := Course.full e) r w) rod,
    fun {_ R} a x i j => ?_⟩
  have d (v) : x.dom e.head (r.cube.obj v) := by
    rcases vbit v with rfl|rfl
    · exact i
    · exact j
  exact invertible _ (a.clears r w x d)

lemma convoy [RoofLaw] {u : Convoy M D 1} (w : e.loom.Candidate u)
    (d : ∀ v, Compatible p (w.runs.cube.obj v)) :
    Conveys (pair (d ⊥)) (pair (d ⊤)) :=
  tile (w.runs.wl p.ok d) ((Course.basics_full False).wl _ _ w.tile w.runs p.ok (w.runs.wl p.ok d))

end Conveys

lemma Dom.mono {x : Context M D} {p q : e.Packet} (w : Dom x q)
    (d : p.val.tag = q.val.tag) (h : In e.st (addr p) (addr q)) :
    Dom x p :=
  ⟨w.1.mono h, by change e.head.Live (x.sheet.tag + p.val.tag); rw [d]; exact w.2⟩

end Taut
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# With the economic tester, raw vacuum comparison into the origin of an atlas
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Taut

open PIT _root_.CategoryTheory DG Supply Cube Program Upper
open scoped Ac

variable {I : Type} {M : Machine I} {S : Stock M}

open Retinue

private lemma song (k : Littoral.Press S.w S.v) (p : S.E.Packet) (z : p.val.tag.width = 0) :
    ∃ a : Song (.pure _ 0) p, Concert a := by
  obtain ⟨f,h⟩ := k _ S.thin_bot
  let a : Song (.pure _ 0) p := fun i _ => f i _
  refine ⟨a,fun n d => ?_⟩
  rw [show payment _ p = _ from zero_add _]
  have t : ∀ᶠ i in S.U.f, ∃ j, (n i).txt = word ((p.val.box i).term j) := by
    filter_upwards [d] with i y
    obtain ⟨j,e⟩ := y
    rw [← e]
    exact ⟨j,Finset.empty_union _⟩
  refine (h _ _ ⟨⟨(parcel p).approaches,?_⟩, (parcel p).usage.mono ?_⟩ z _ ?_).1
  · filter_upwards [t,(parcel p).term] with i y u
    obtain ⟨j,e⟩ := y
    rw [e]
    exact (u j).2
  · filter_upwards [t] with i y
    obtain ⟨j,e⟩ := y
    rw [e]
    exact p.val.box.subset_use i j
  · filter_upwards [d] with i y
    obtain ⟨_,e⟩ := y
    rw [← e]
    rfl

private lemma one (b : S.E.Basic) (p : S.E.Packet) (z : p.val.tag = 0)
    (g : ∀ i j, ((p.val.box i).term j).g = 0) (w : ∀ᶠ i in S.U.f, Upper.wt p i = 1) :
    Nonempty (p ≅ S.E.unit) := by
  refine Nonempty.map Bridge.iso (bridge (r := S.E.region) z (.of_forall fun _ => le_rfl) ?_)
  filter_upwards [b.guard,b.bank,w] with i a k r
  refine seals_single a.2 k _ (g i) (Eq.trans ?_ r.symm)
  change (M.bench i).rank (tUnit _) = _
  simp

lemma aboard {q : S.E.Packet} (r : rk q = 1) : Aboard q := by
  have t := wt_tends q
  rw [r] at t
  filter_upwards [t.eventually (lt_mem_nhds zero_lt_one)] with i hi
  by_contra! n
  have z : Upper.wt q i = 0 := Finset.sum_eq_zero (fun j _ => isEmptyElim j)
  exact hi.ne z.symm

lemma insert [RoofLaw] (k : Littoral.Press S.w S.v) (b : S.E.Basic)
    {p q : S.E.Packet} (p1 : rk p = 1) (q1 : rk q = 1) (z : q.val.tag = 0)
    (w : ∀ᶠ i in S.U.f, Upper.wt q i = 1) (d : Compatible p q) :
    Conveys p (pair d) := by
  let x := Word.pure S.E 0
  have ax := sym (x.compatible (p := q) (Away.empty _).symm)
  obtain ⟨a,h⟩ := song k q (by rw [z]; rfl)
  have r := Retinue.candidate a ax b h
  have m (v) : Compatible p (deck a ax v) :=
    compat.mpr (((Away.empty _).join (compat.mp d)).of (footprint a v))
  have bot := one b (deck a ax ⊥) (Retinue.bot_tag a) (bot_grade a)
    (w.mono fun i e => (congrFun (Retinue.wt a ⊥) i).trans e)
  have pure := one b x.pkt rfl (fun _ _ => deg_empty) (.of_forall (x.weight_eq ·))
  have vac (p) := sym (Edict.unit_compatible (e := S.E) p)
  let i := (whiskIso (m ⊥) (vac p) bot.some ≪≫ Edict.right b p)
  let j := (top_perm a ax b).some ≪≫ whiskIso ax (vac q) pure.some ≪≫ Edict.right b q
  have flip (v x) (h : Dom x (pair d)) : Dom x (pair (m v)) := by
    refine h.mono ?_ ((pairIn _).trans (((aboard q1).inLeft d).join
      ((footprint a v).trans ((In.empty _).join ((aboard p1).inRight d)))))
    change _ + (obj a v).tag = _ + q.val.tag
    rcases vbit v with rfl|rfl
    · rw [Retinue.bot_tag,z]
    · rw [top_tag, show payment _ q = _ from zero_add _]
  exact .trans (.ofIso i.symm) (.trans (.convoy r m)
    (.ofIso (whiskIso (m ⊤) d j)) (fun x _ => flip _ x))
    (fun x _ => flip _ x)

open Grid Grid.Noon

lemma weight_zero {n} (b : Blade S.E n) :
    ∀ᶠ i in S.U.f, weight M (b.g.box 0) i = 1 := by
  filter_upwards [b.lic.sound, b.lic.rank] with i hs hr
  have card : Fintype.card (Box.idx n (b.g.k i) 0) = side n (b.g.k i) ^ n := by
    rw [Fintype.card_congr (Box.chart ..)]
    simp [Box.width]
  change ∑ _ : Box.idx n (b.g.k i) 0, (M.bench i).rank (b.g.aux i ⊗ₒ (b.g.rack i).ped) = _
  have ne : (side n (b.g.k i) : ℝ)^n ≠ 0 := by unfold side; positivity
  simp [hs.rank, hr, card, ne]

variable [RoofLaw] (k : Littoral.Press S.w S.v) (b : S.E.Basic)
  {σ : Type} {d : σ → ℕ} {o : Entry I Idle} {θ : σ → ℚ →+ Entry I Idle}
  {A : Atlas M d} {r : σ → Region M}

include k b

private lemma insert_list (w : A.Licit S.E o θ r)
    {p : S.E.Packet} (g : p.val = ⟨A.origin,o⟩) (l : List σ) (n : l.Nodup) :
    ∃ q : S.E.Packet, q.val = ⟨A.boxList l 0,o⟩ ∧
      Conveys p q ∧ rk q = 1 ∧
      ∀ c, c ∉ l → Away S.s (A.axis c).whole (addr q) := by
  induction l with
  | nil =>
    refine ⟨p, g, .ofIso (.refl _), by rw [rk,g]; exact w.rank, fun c _ => (Away.symm ?_)⟩
    rw [addr,g]
    exact w.fresh c
  | cons a l ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp n
    obtain ⟨q,e,h,r,f⟩ := ih n
    let u : Blade S.E (d a) := ⟨_,_,_,w.axis a,w.fee a⟩
    let x : S.E.Packet := ⟨u.sheet 0,u.ok 0⟩
    have i : In S.s (addr x) (A.axis a).whole := .of_forall (u.footprint 0)
    have t := compat.mpr ((f a m).symm.of i)
    have z : x.val.tag = 0 := map_zero (θ a)
    have one : rk x = 1 := u.rank_one 0
    refine ⟨pair t, ?_, h.trans (insert k b r one z (weight_zero u) t)
      (fun _ _ a => a.mono (show _ = _ + x.val.tag by rw [z,add_zero]) ((aboard one).inLeft t)),
      by rw [rk_pair,r,one,mul_one],
      fun c hc => ?_⟩
    · change (⟨_,q.val.tag + x.val.tag⟩ : Sheet _ _) = _
      rw [z,add_zero,e]
      rfl
    · simp only [List.mem_cons, not_or] at hc
      exact (f c hc.2).pair (Away.of (w.disj hc.1) i) t

lemma tied [Finite σ] (w : A.Licit S.E o θ r)
    {p q : S.E.Packet} (g : p.val = ⟨A.origin,o⟩) (j : q.val = A.sheet o θ 0) :
    Conveys p q := by
  obtain ⟨x,e,h,_⟩ := insert_list k b w g (Atlas.order σ) (Finset.nodup_toList _)
  have : q = x := by
    suffices q.val = x.val by cases q; cases x; cases this; rfl
    rw [e,j,Atlas.sheet,show Atlas.tag o θ 0 = o by simp [Atlas.tag]]
    rfl
  exact this.symm ▸ h

end Taut
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
