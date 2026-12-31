module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.LooseCubes
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Seal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Sum
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Assemble

/-!
# Positive identification of repetitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube Filter

open Limits Topology

private lemma beam_strict [Serre.Available.{0}] [FoilLaw] (c : S.Torch)
    {p q : S.PacketL} {f : p ⟶ q}
    (h : ∀ {m u r}, HasMass S.s m u.box r →
      Glint S.s m (u * p.val) → Glint S.s m (u * q.val) → IsIso (seeL u f)) :
    S.PositiveL (Taut.beam f) := by
  obtain ⟨_,r⟩ := representsL (Taut.beam f)
  refine r.positive (c.up ?_)
  intro m u _ v g
  apply (r.exact_iff
    (D := fun x => Glint S.s m (u*x.val)) (fun _ => c.check.bright) g).mpr
  exact Taut.acyclic _ (h v (g ⊥) (g ⊤))

abbrev rkL (p : S.PacketL) := S.testL.rank p
abbrev wtL (p : S.PacketL) := weight M p.val.box

/-- Repetitions of a common word. -/
def SlotL (x : I → Tokens) (p : S.PacketL) :=
  ∀ᶠ i in S.U.f, ∀ j, ((p.val.box i).term j).g = deg (x i)

namespace SlotL

/-- All terms of `q` also occur (up to spectator) in `p`. -/
structure Carried (s : Station I) (p q : Sheet M.N Idle) : Prop where
  tag : q.tag = p.tag
  term : ∀ᶠ i in s.U.f, ∀ j, ∃ k,
    ((q.box i).term j).g = ((p.box i).term k).g

section
variable {s : Station I} {p q : Sheet M.N Idle}

private lemma Carried.sub (g : Carried s p q) : In s q.box.use p.box.use := by
  filter_upwards [g.term] with i h
  refine q.box.use_subset i fun j => ?_
  obtain ⟨k,e⟩ := h j
  rw [word,e]
  exact p.box.subset_use i k

lemma Carried.ok (a : S.Ideal) (g : Carried S.s p q) (b : S.OKL p)
    {z} (t : Tendsto (weight M q.box) S.U.f (𝓝 z)) : S.OKL q := by
  refine ⟨⟨⟨?_,b.allowed.mono g.sub,?_⟩, b.usage.mono g.sub, bounded_above t⟩,
    a.mono b.policy g.sub⟩
  · rw [g.tag]; exact b.approaches
  rw [g.tag]
  filter_upwards [g.term,b.term] with i h w j
  obtain ⟨k,e⟩ := h j
  dsimp only
  rw [word,e]
  exact w k

private lemma Carried.glint (g : Carried s p q) {m} (b : Glint s m p)
    {z} (t : HasMass s m q.box z) : Glint s m q := by
  refine ⟨⟨⟨?_,b.allowed.mono g.sub,?_⟩, b.regular.mono g.sub, ?_, bounded_above t⟩, ?_⟩
  · rw [g.tag]; exact b.approaches
  · rw [g.tag]
    filter_upwards [g.term,b.term] with i h w j
    obtain ⟨k,e⟩ := h j
    dsimp only
    rw [word,e]
    exact w k
  · filter_upwards [g.term,b.badge] with i h w
    refine ⟨fun j => ?_,w.2⟩
    obtain ⟨k,e⟩ := h j
    rw [word,e]
    exact w.1 k
  · rw [g.tag]; exact b.white

private lemma Carried.mul (g : Carried s p q) (u) : Carried s (u*p) (u*q) := by
  refine ⟨congrArg (u.tag + ·) g.tag, ?_⟩
  filter_upwards [g.term] with i h
  rintro ⟨j,l⟩
  obtain ⟨k,e⟩ := h l
  exact ⟨(j,k),congrArg (((u.box i).term j).g + ·) e⟩

end

variable {p q r : S.PacketL} {x : I → Tokens}
variable (b : S.E.Basic) (a : S.Ideal)

private lemma transfer (g : Carried S.s p.val q.val) {m u z} (v : HasMass S.s m u.box z)
    (h : Glint S.s m (u * p.val)) : Glint S.s m (u * q.val) :=
  (g.mul u).glint h (mass_mulL v (boundL q).toBroadL)

lemma occupied (h : rkL p ≠ 0) :
    ∀ᶠ i in S.U.f, Nonempty (p.val.box i).idx.el := by
  have t : Tendsto (wtL p) S.U.f (𝓝 (rkL p)) := (boundL p).tends
  filter_upwards [t.eventually_ne h] with i w
  by_contra! e
  exact w (Finset.sum_of_isEmpty _)

lemma goHere (le : p.val.tag.width ≤ q.val.tag.width)
    {f} (v : f.Uses S.U S.w.region) : S.bookL.Go false p.val q.val f :=
  goL.mp (go le v)

private lemma bridge (t : p.val.tag.width = q.val.tag.width)
    (h : ∀ᶠ i in S.U.f, ∃ f : Upper.YMat M i (p.val.box i) (q.val.box i), ∃ g,
      Upper.Seals S.E.guard S.w.region i f g) : Nonempty (p ≅ q) := by
  choose! f g k using (fun i (z : ∃ f : Upper.YMat M i (p.val.box i) (q.val.box i), ∃ g,
    Upper.Seals S.E.guard S.w.region i f g) => z)
  have h := h.mono k
  have u : Upper.Sealed S.E S.w.region (p := p.val.box) (q := q.val.box)
      (fun i _ => f i) := h.mono fun _ z _ => z.forth
  have v : Upper.Sealed S.E S.w.region (p := q.val.box) (q := p.val.box)
      (fun i _ => g i) := h.mono fun _ z _ => z.fro
  exact ⟨Program.arrowIso (goHere t.le u.uses) (goHere t.ge v.uses)
    (h.mono fun _ z _ => z.to_fro) (h.mono fun _ z _ => z.fro_to)⟩

def Added (p q r : S.PacketL) :=
  ∃ (i : p ⟶ r) (j : q ⟶ r) (f : r ⟶ p) (g : r ⟶ q),
    i ≫ f = 𝟙 _ ∧ f ≫ i + g ≫ j = 𝟙 _

include b in
private lemma split_plus (k : p.val.tag = q.val.tag)
    (g : S.OKL (p.val.plus q.val)) :
    Added p q ⟨_,g⟩ := by
  let w : S.PacketL := ⟨_,g⟩
  have e : q.val.tag.width = w.val.tag.width := congrArg Entry.width k.symm
  have gogo (x y : S.PacketL) (f) (t : x.val.tag.width ≤ y.val.tag.width)
      (s : Upper.Sealed S.E S.w.region f) :
      S.bookL.Go false x.val y.val f := goHere t s.uses
  have inl := gogo p w (fun i _ => Mat.inl _ _ (p.val.box i) (q.val.box i)) le_rfl
    (b.good.mono fun _ j _ => Upper.Seal.rows j (fun _ => .id j))
  have inr := gogo q w (fun i _ => Mat.inr _ _ (p.val.box i) (q.val.box i)) e.le
    (b.good.mono fun _ j _ => Upper.Seal.rows j (fun _ => .id j))
  have fst := gogo w p (fun i _ => Mat.fst _ _ (p.val.box i) (q.val.box i)) le_rfl
    (b.good.mono fun _ j _ => Upper.Seal.cols j (fun _ => .id j))
  have snd := gogo w q (fun i _ => Mat.snd _ _ (p.val.box i) (q.val.box i)) e.ge
    (b.good.mono fun _ j _ => Upper.Seal.cols j (fun _ => .id j))
  refine ⟨S.bookL.arrow _ _ _,S.bookL.arrow _ _ _,S.bookL.arrow _ _ _,S.bookL.arrow _ _ _,
    (S.bookL.arrow_comp inl fst).trans ?_,
    (congrArg₂ _ (S.bookL.arrow_comp fst inl) (S.bookL.arrow_comp snd inr)).trans ?_⟩
  · exact congrArg (S.bookL.arrow _ _) (MX.ext fun _ _ => Mat.inl_fst ..)
  · rw [← map_add]
    exact congrArg (S.bookL.arrow _ _) (MX.ext fun _ _ => Mat.plus_total ..)

private lemma inherits (h : SlotL x p) (g : Carried S.s p.val q.val) : SlotL x q := by
  filter_upwards [h,g.term] with i a b j
  obtain ⟨k,e⟩ := b j
  exact e.trans (a k)

section
include a b

private lemma single (h : SlotL x p) (d : rkL p ≠ 0) (f : I → ℝ) (n : ∀ i, 0 ≤ f i) {z}
    (t : Tendsto f S.U.f (𝓝 z)) :
    ∃ q : S.PacketL, Carried S.s p.val q.val ∧ rkL q = z ∧ wtL q = f ∧
      ∀ r : S.PacketL, r.val.tag.width = p.val.tag.width →
        SlotL x r → wtL r = f → Nonempty (r ≅ q) := by
  choose X w using fun i => (M.bench i).has_rank _ (n i)
  let y : Sheet M.N Idle := ⟨Batch.word x X,p.val.tag⟩
  have g : Carried S.s p.val y := by
    refine ⟨rfl,?_⟩
    filter_upwards [h,occupied d] with i v k j
    exact ⟨_,(v k.some).symm⟩
  have u : weight M y.box = f := funext fun i => (weight_word ..).trans (w i)
  rw [← u] at t
  let q : S.PacketL := ⟨_,g.ok a (boundL p) t⟩
  refine ⟨q,g,tendsto_nhds_unique (boundL q).tends t,u,?_⟩
  intro r e v m
  apply bridge (q := q) e
  filter_upwards [v,b.guard,b.bank] with i d c k
  exact Upper.seals_single c.2 k _ d ((w i).trans (congrFun m.symm i))

def Padded (p y : S.PacketL) :=
  Carried S.s p.val y.val ∧ ∃ r : S.PacketL, Carried S.s p.val r.val ∧ rkL r = 0 ∧ Added p r y

private lemma pad (h : SlotL x p) (d : rkL p ≠ 0)
    (f : I → ℝ) (l : wtL p ≤ f) (t : Tendsto f S.U.f (𝓝 (rkL p))) :
    ∃ y : S.PacketL, Padded p y ∧ wtL y = f := by
  have s : Tendsto (f - wtL p) S.U.f (𝓝 (rkL p - rkL p)) := t.sub (boundL p).tends
  rw [sub_self] at s
  obtain ⟨r,v,z,u,_⟩ := single b a h d (f - wtL p) (fun i => sub_nonneg.mpr (l i)) s
  have g : Carried S.s p.val (p.val.plus r.val) := by
    refine ⟨rfl,?_⟩
    filter_upwards [v.term] with i w
    rintro (j|j)
    · exact ⟨j,rfl⟩
    · exact w j
  have e : weight M (p.val.plus r.val).box = wtL p + wtL r :=
    funext (Upper.weight_plus _ _ _)
  rw [u,add_sub_cancel] at e
  rw [← e] at t
  exact ⟨⟨_,g.ok a (boundL p) t⟩,⟨g,_,v,z,split_plus b v.tag.symm _⟩,e⟩

private lemma padding (h : SlotL x p) (g : SlotL x q)
    (u : p.val.tag.width = q.val.tag.width) (d : rkL p ≠ 0) (w : rkL p = rkL q) :
    ∃ p' q', Padded p p' ∧ Padded q q' ∧ Nonempty (p' ≅ q') := by
  have t : Tendsto (fun i => max (wtL p i) (wtL q i)) S.U.f (𝓝 (max (rkL p) (rkL q))) :=
    (boundL p).tends.max (boundL q).tends
  rw [w,max_self] at t
  obtain ⟨q',k,z⟩ := pad b a g (w ▸ d) _ (fun _ => le_max_right ..) t
  rw [← w] at t
  obtain ⟨p',j,y⟩ := pad b a h d _ (fun _ => le_max_left ..) t
  obtain ⟨_,_,_,_,v⟩ := single b a h d _
    (fun _ => le_sup_of_le_left (weight_nonneg ..)) t
  obtain ⟨i⟩ := v p' (by rw [j.1.tag]) (inherits h j.1) y
  obtain ⟨l⟩ := v q' (by rw [k.1.tag,u]) (inherits g k.1) z
  exact ⟨_,_,j,k,⟨i ≪≫ l.symm⟩⟩
end

variable [Serre.Available.{0}] (c : S.Torch)
include c

private lemma blank {m u z} (v : HasMass S.s m u.box z)
    (g : Glint S.s m (u * p.val)) (h : rkL p = 0) :
    IsZero (S.reader.obj (u * p.val)) :=
  c.check.dust g (by
    simpa only [show rank M S.U p.val.box = _ from h,mul_zero] using!
      mass_mulL v (boundL p).toBroadL)

private lemma identifies (d : Padded p q) :
    ∃ (i : p ⟶ q) (f : q ⟶ p), ∀ {m u z}, HasMass S.s m u.box z →
      Glint S.s m (u * p.val) →
      S.Fit (u * q.val) ∧ IsIso (seeL u i) ∧ IsIso (seeL u f) := by
  obtain ⟨k,r,l,z,i,j,f,g,h,e⟩ := d
  refine ⟨i,f,fun {m u _} v t => ?_⟩
  have x := c.check.bright t
  have y := c.check.bright (transfer k v t)
  have w := c.check.bright (transfer l v t)
  have n : seeL u j = 0 := (blank c v (transfer l v t) z).eq_of_src ..
  apply_fun seeL u at h
  rw [seeL_comp _ _ x y x, seeL_id x] at h
  apply_fun seeL u at e
  rw [seeL_add, seeL_comp _ _ y x y, seeL_comp _ _ y w y, n,
    comp_zero,add_zero,seeL_id y] at e
  exact ⟨y,⟨_,h,e⟩,⟨_,e,h⟩⟩

theorem identified_padding [FoilLaw] (w : rkL p = rkL q)
    (pad : rkL p ≠ 0 → ∃ p' q', Padded p p' ∧ Padded q q' ∧ Nonempty (p' ≅ q')) :
    ∃ f : p ⟶ q, S.PositiveL (Taut.beam f) := by
  by_cases d : rkL p = 0
  · exact ⟨0,beam_strict c (fun v j k =>
      (blank c v j d).isIso (blank c v k (w ▸ d)) _)⟩
  obtain ⟨p',q',j,k,⟨e⟩⟩ := pad d
  obtain ⟨i,_,s⟩ := identifies c j
  obtain ⟨_,f,t⟩ := identifies c k
  refine ⟨i ≫ e.hom ≫ f,beam_strict c ?_⟩
  intro m u z v l r
  obtain ⟨L,_,_⟩ := s v l
  obtain ⟨R,_,_⟩ := t v r
  rw [seeL_comp _ _ (c.check.bright l) L (c.check.bright r),
    seeL_comp _ _ L R (c.check.bright r)]
  have : IsIso (seeL u e.hom) :=
    ⟨seeL u e.inv, by rw [← seeL_comp _ _ L R L,e.hom_inv_id,seeL_id L],
      by rw [← seeL_comp _ _ R L R,e.inv_hom_id,seeL_id R]⟩
  infer_instance

include b a

theorem identified [FoilLaw] (h : SlotL x p) (g : SlotL x q)
    (u : p.val.tag.width = q.val.tag.width) (w : rkL p = rkL q) :
    ∃ f : p ⟶ q, S.PositiveL (Taut.beam f) := by
  exact identified_padding c w (fun d => padding b a h g u d w)

end SlotL

private lemma endpoints (i : Vtx 1) : i = ⊥ ∨ i = ⊤ := by
  cases e : i 0
  · left; funext j; rw [Subsingleton.elim j 0,e]; rfl
  · right; funext j; rw [Subsingleton.elim j 0,e]; rfl

variable [Serre.Available.{0}]

lemma PositiveL.rod {X : Vtx 1 ⥤ S.PacketL} (p : S.PositiveL X)
    (b : S.BrightL)
    {m u r} (v : HasMass S.s m u.box r)
    (l : GlintL S.s m (u * (X.obj ⊥).val)) (h : GlintL S.s m (u * (X.obj ⊤).val)) :
    IsIso (seeL u (X.map Taut.rod)) := by
  have g : ∀ i, GlintL S.s m (u * (X.obj i).val) := by
    intro i
    rcases endpoints i with rfl | rfl <;> assumption
  exact Taut.invertible _ (p v g (fun x => GlintL S.s m (u * x.val)) (fun _ => b) g)

theorem slot_identified [FoilLaw] (b : S.E.Basic) (a : S.Ideal) (c : S.Torch)
    {p q : S.Packet} {x}
    (h : SlotL x (S.inclusion.f.obj p)) (g : SlotL x (S.inclusion.f.obj q))
    (u : p.val.tag.width = q.val.tag.width) (w : S.test.rank p = S.test.rank q) :
    ∃ f : p ⟶ q, S.Positive (Taut.beam f) := by
  obtain ⟨y,e⟩ := SlotL.identified b a c h g u w
  obtain ⟨f,rfl⟩ := S.inclusion.f.map_surjective y
  refine ⟨f,(positive_via c).mpr ?_⟩
  intro _ _ _ v k _ _ _
  exact Taut.acyclic _ (PositiveL.rod e c.bright v (k ⊥) (k ⊤))

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
