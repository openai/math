module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Packet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SliceModel
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# Closure of packets under composition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites LoomBundle

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}


namespace Collapse

variable {S : Type} (P : Sheet D S)
  {X Y : D.Test}

abbrev keys : Pre.{1} D :=
  ⟨P.slices.val,P.slices.map,P.slices.map_id,P.slices.map_comp⟩
abbrev π := P.slices.proj
abbrev test {X : D.Test} (a : (keys P).obj X) := P.slices.test X a
abbrev map (f : Y ⟶ X) (a) : test P ((keys P).res f a) ⟶ test P a :=
  P.slices.arr f rfl

variable {P} (W : Pre.{1} P.slices.site) {A B : P.slices.site.Test}

abbrev vals (X) := Σ a : (keys P).obj X, W.obj (test P a)

def restrict (f : Y ⟶ X) (w : vals W X) : vals W Y :=
  ⟨_,W.res (map P f w.1) w.2⟩

abbrev tag (A : P.slices.site.Test) (s : W.obj A) : vals W ((π P).obj A) :=
  ⟨P.slices.label A,s⟩

theorem restrict_tag (f : A ⟶ B) (s : W.obj B) :
    restrict W ((π P).map f) (tag W B s) = tag W A (W.res f s) := by
  obtain ⟨R,x,a⟩ := A
  obtain ⟨f,(h : a = _)⟩ := f
  change (⟨R,x⟩ : D.Test) ⟶ ((π P).obj B) at f
  change a = P.slices.map f (P.slices.label B) at h
  subst a
  rfl

def total : Pre D where
  obj := vals W
  res := restrict W
  res_id := by
    rintro _ ⟨a,s⟩
    simpa using restrict_tag W (𝟙 (test P a)) s
  res_comp := by
    rintro _ _ _ f g ⟨a,s⟩
    have h := restrict_tag W (map P f _ ≫ map P g a) s
    rw [W.res_comp] at h
    exact h

variable {W}

lemma tag_inj {s t : W.obj A} (h : tag W A s = tag W A t) : s = t := by
  cases h; rfl

lemma tagged (w : vals W ((π P).obj A)) (h : w.1 = P.slices.label A) :
    ∃ s, tag W A s = w := by
  obtain ⟨_,w⟩ := w
  cases h
  exact ⟨_,rfl⟩

lemma tag_map (f : A ⟶ B) s :
    (total W).res ((π P).map f) (tag W B s) = tag W A (W.res f s) :=
  restrict_tag W f s

variable [IsPrest D]

variable (P) in
private theorem keysSheafy : (keys P).Sheafy := by
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  refine Pre.transport (letters_sheafy P)
    (fun _ a => (⟨a.down.val,a.down.property.continuous⟩ : C(_,S))) (fun _ _ => rfl)
    (fun _ => ⟨fun a b e => ULift.ext _ _ (Subtype.ext
      (congrArg (fun c : C(_,S) => ⇑c) e)),?_⟩)
  intro (c : C(_,S))
  exact ⟨⟨c,locallyDiscrete c.continuous⟩,rfl⟩

theorem sheafy (w : W.Sheafy) : (total W).Sheafy := by
  refine Pre.ofPatch fun {X} p => ?_
  obtain ⟨a,ha,ua⟩ := (keysSheafy P).push (fun _ => Sigma.fst) (fun _ _ => rfl) p
  have key {B} (f : B ⟶ test P a) t (h : p.at_ ((π P).map f) t) :
      t.1 = P.slices.label B :=
    (ha _ _ h).symm.trans (Eq.symm (P.slices.proj_matches f))
  let q : W.Patch (test P a) := {
    at_ f t := p.at_ ((π P).map f) (tag W _ t)
    stable f t h g := by
      rw [DisplayMap.map_comp,← tag_map]
      exact p.stable _ _ h _
    unique _ _ _ h k := tag_inj (p.unique _ h k)
    covers := (p.covers.comap (X := test P a) (π P)).mono (by
      rintro B f ⟨t,h⟩
      obtain ⟨s,rfl⟩ := tagged t (key f t h)
      exact ⟨s,h⟩)
  }
  obtain ⟨s,hs,us⟩ := w.patch q
  refine ⟨tag W _ s, ?_, ?_⟩
  · intro Y f t h
    obtain ⟨r,rfl⟩ := tagged (A := test P ((keys P).res f a)) t (key (map P f a) t h)
    exact congrArg (tag W _) (hs (map P f a) r h)
  · intro t h
    have e : t.1 = a := ua _ fun _ f u m => congrArg Sigma.fst (h f u m)
    obtain ⟨s',rfl⟩ := tagged (A := test P a) t e
    apply congrArg (tag W _)
    exact us _ fun _ f _ m => tag_inj ((tag_map f s').symm.trans (h _ _ m))

variable {I : Type}
variable (P) in
private def first (X) : Panel (keys P) S X where
  lab i := ⟨fun _ => i, .const _⟩
  apart f _ _ e x := EquivLike.injective (P.trans f x) (congrArg (fun t => t.down.val x) e)
  hit {Y} f a := by
    let c x := (P.trans f x)⁻¹ (a.down.val x)
    have lc : IsLocallyConstant c :=
      ((locallyDiscrete (P.trans f).continuous).prodMk a.down.property).comp (fun z => z.1⁻¹ z.2)
    refine (locally_const lc).mono ?_
    rintro _ g ⟨s,h⟩
    refine ⟨s, ULift.ext _ _ (Subtype.ext (funext fun x => ?_))⟩
    change P.trans g x _ = P.trans (g ≫ f) x s
    rw [P.trans_comp,← h x, Shuffle.mul_apply]
    exact congrArg _ (Shuffle.apply_inv_apply _ _).symm

private theorem second {a : (keys P).obj X} (q : Panel W I (test P a))
    (f : Y ⟶ X) (w : (total W).obj Y) (h : w.1 = (keys P).res f a) :
    Locally Y (fun _ g => ∃ i, (total W).res g w =
      (total W).res (g ≫ f) (tag W _ (q.lab i))) := by
  obtain ⟨s,rfl⟩ := tagged (A := test P ((keys P).res f a)) w h
  refine (q.hit (map P f a) s).map (π P) ?_
  rintro _ g ⟨i,hg⟩ _ b
  refine ⟨i,?_⟩
  erw [Category.assoc,(total W).res_comp,tag_map,hg,← tag_map,← (total W).res_comp]
  rfl

private def both (p : Panel (keys P) S X) (q : ∀ i, Panel W I (test P (p.lab i))) :
    Panel (total W) (S × I) X where
  lab j := tag W _ ((q j.1).lab j.2)
  apart := by
    rintro Y f ⟨i,m⟩ ⟨j,n⟩ h x
    have e : i = j := p.apart f (congrArg Sigma.fst h) x
    subst j
    exact Prod.ext rfl ((q i).apart (map P f _) (tag_inj h) x)
  hit f s := by
    refine (p.hit f s.1).bind ?_
    rintro _ g ⟨i,h⟩
    refine (second (q i) (g ≫ f) ((total W).res g s) h).mono ?_
    rintro _ b ⟨j,e⟩
    exact ⟨(i,j),by rw [(total W).res_comp,Category.assoc,e]⟩

private theorem slots (w : Splits W I) (a : (keys P).obj X) :
    Locally X (fun _ f => Nonempty (Panel W I (test P ((keys P).res f a)))) := by
  refine (w (test P a)).map (π P) ?_
  rintro A g ⟨p⟩ _ b
  rw [(keys P).res_comp,
    show (keys P).res ((π P).map g) a = P.slices.label A from Eq.symm (P.slices.proj_matches g)]
  exact ⟨p.res (map P b _)⟩

theorem packet [Finite S] (h : Packet W) : Packet (total W) := by
  obtain ⟨w,I,hI,k⟩ := h
  refine ⟨sheafy w,S × I,inferInstance,fun X => ?_⟩
  classical
  cases nonempty_fintype S
  let p := first P X
  have many (t : Finset S) : Locally X (fun _ f =>
      ∀ i ∈ t, Nonempty (Panel W I (test P ((p.res f).lab i)))) := by
    induction t using Finset.induction_on with
    | empty => exact Locally.all (by simp)
    | @insert i t _ ih =>
      refine ((slots k (p.lab i)).and ih).mono ?_
      rintro _ _ ⟨a,b⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact a
      exact b j hj
  exact (many Finset.univ).mono (fun _ f a =>
    ⟨both (p.res f) (fun i => (a i (Finset.mem_univ _)).some)⟩)

end Collapse

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
