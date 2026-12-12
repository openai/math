module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExcision

/-!
# Product-shaped complexes

Suppose each term in a complex is a product of groups over some index set.
Think, e.g., of singular cochains (with an index set per degree), or
Godement cochains (fixed index set). Under an excision hypothesis on
the index sets, a square of maps of such complexes gives rise to a
Mayer–Vietoris sequence. We present the case with a fixed index set here.
-/

@[expose] public section

open Set Function

namespace OAI.NumberTheory.Transcendence

variable {X Z Y W : Type*}

lemma Excises.mem_iff {i : Z → X} {f : Y → X} {g : W → Z} {j : W → Y}
    (sq : Excises g j i f) (y) : y ∈ range j ↔ f y ∈ range i := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,sq.comm w⟩
  · rintro ⟨z,h⟩
    obtain ⟨w,-,hw⟩ := sq.pull _ _ h
    exact ⟨w,hw⟩

namespace Cx
universe u

structure ProductShape (A : Cx) (X : Type*) where
  part : X → ℤ → AddCommGrpCat.{u}
  ev (x : X) (k : ℤ) : A.E k →+ part x k
  bijective (k : ℤ) : Bijective (fun a x => ev x k a)

namespace ProductShape

variable {A : Cx} {B : Cx} {C : Cx} {D : Cx}

lemma ext_ev (P : ProductShape A X) {k} {a a' : A.E k}
    (h : ∀ x, P.ev x k a = P.ev x k a') : a = a' :=
  (P.bijective k).injective (funext h)

lemma exists_ev (P : ProductShape A X) {k} (d : ∀ x, P.part x k) :
    ∃ a, ∀ x, P.ev x k a = d x := by
  obtain ⟨a,h⟩ := (P.bijective k).surjective d
  exact ⟨a, congrFun h⟩

/-- `u` induces a bijection of components from `x` to `z`. -/
def Match (P : ProductShape A X) (Q : ProductShape B Z)
    (u : A ⟶ₖ B) (x : X) (z : Z) : Prop :=
  ∀ k, ∃ v : P.part x k → Q.part z k, Bijective v ∧
    ∀ a, Q.ev z k (u.f k a) = v (P.ev x k a)

variable {P : ProductShape A X} {Q : ProductShape B Z} {R : ProductShape C Y}
  {S : ProductShape D W} {i : Z → X} {t : A ⟶ₖ B}

lemma Match.eq_iff {x z} (h : P.Match Q t x z) {k} (a a' : A.E k) :
    Q.ev z k (t.f k a) = Q.ev z k (t.f k a') ↔ P.ev x k a = P.ev x k a' := by
  obtain ⟨v,hv,e⟩ := h k
  rw [e, e, hv.injective.eq_iff]

lemma Match.lift {x z} (h : P.Match Q t x z) {k} (d : Q.part z k) :
    ∃ c, ∀ a, P.ev x k a = c → Q.ev z k (t.f k a) = d := by
  obtain ⟨v,hv,e⟩ := h k
  obtain ⟨c,rfl⟩ := hv.surjective d
  exact ⟨c, fun a ha => (e a).trans (congrArg _ ha)⟩

lemma injective (h : ∀ z, P.Match Q t (i z) z) (hi : Surjective i) (k) :
    Injective (t.f k) := by
  refine fun a a' he => P.ext_ev fun x => ?_
  obtain ⟨z,rfl⟩ := hi x
  exact ((h z).eq_iff ..).mp (congrArg _ he)

lemma exists_lift (h : ∀ z, P.Match Q t (i z) z) (hi : Injective i) {k} (a : B.E k)
    (d : ∀ x ∉ range i, P.part x k) :
    ∃ p, t.f k p = a ∧ ∀ x hx, P.ev x k p = d x hx := by
  have h' (x) : ∃ c, (∀ hx, c = d x hx) ∧ ∀ p, P.ev x k p = c → ∀ z, i z = x →
      Q.ev z k (t.f k p) = Q.ev z k a := by
    by_cases hx : x ∈ range i
    · obtain ⟨z,rfl⟩ := hx
      obtain ⟨c,hc⟩ := (h z).lift (Q.ev z k a)
      exact ⟨c, fun e => (e ⟨_,rfl⟩).elim, fun p hp z' e => hi e ▸ hc p hp⟩
    · exact ⟨d x hx, fun _ => rfl, fun _ _ _ e => (hx ⟨_,e⟩).elim⟩
  choose c hc h' using h'
  obtain ⟨p,hp⟩ := P.exists_ev c
  exact ⟨p, Q.ext_ev (fun z => h' _ p (hp _) z rfl), fun x hx => (hp x).trans (hc x hx)⟩

lemma surjective (h : ∀ z, P.Match Q t (i z) z) (hi : Injective i) (k) :
    Surjective (t.f k) := by
  intro a
  obtain ⟨p,hp,-⟩ := exists_lift h hi a fun _ _ => 0
  exact ⟨p,hp⟩

/-- Product excision. Only the two horizontal maps, and the left map on
the index complement, have to preserve the product structures. -/
lemma shortExact {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D} {f : Y → X} {g : W → Z} {j : W → Y}
    (e : Excises g j i f) (sq : r.comp t = b.comp l)
    (ht : ∀ z, P.Match Q t (i z) z)
    (hl : ∀ y ∉ range j, P.Match R l (f y) y)
    (hb : ∀ w, R.Match S b (j w) w) :
    ShortExact (prod.lift t l) (MV.diff r b) where
  inj k a a' h := by
    refine P.ext_ev fun x => ?_
    by_cases hx : x ∈ range i
    · obtain ⟨z,rfl⟩ := hx
      exact ((ht z).eq_iff ..).mp (congrArg _ (congrArg prod.fst h))
    · obtain ⟨y,rfl,-⟩ := e.lifts x hx
      exact ((hl y (mt (e.mem_iff _).mp hx)).eq_iff ..).mp
        (congrArg _ (congrArg prod.snd h))
  surj k d := by
    obtain ⟨c,hc⟩ := surjective hb e.mono' _ (-d)
    refine ⟨prod.mk 0 c, ?_⟩
    change r.f k 0 - b.f k c = d
    rw [hc, map_zero, zero_sub, neg_neg]
  exact k p := by
    refine ⟨fun h => ?_, ?_⟩
    · have h := sub_eq_zero.mp (MV.diff_f r b p ▸ h)
      have aux (x) (hx : x ∉ range i) :
          ∃ d, ∀ a, P.ev x k a = d → ∀ y, f y = x →
            R.ev y k (l.f k a) = R.ev y k (prod.snd p) := by
        obtain ⟨y,rfl,h'⟩ := e.lifts _ hx
        obtain ⟨d,hd⟩ := (hl y (mt (e.mem_iff _).mp hx)).lift (R.ev y k (prod.snd p))
        exact ⟨d, fun a ha y' hy => h' y' hy ▸ hd a ha⟩
      choose d hd using aux
      obtain ⟨a,ha,hx⟩ := exists_lift ht e.mono (prod.fst p) d
      refine ⟨a, prod.ext ha (R.ext_ev fun y => ?_)⟩
      by_cases hy : f y ∈ range i
      · obtain ⟨w,rfl⟩ := (e.mem_iff _).mpr hy
        refine ((hb w).eq_iff ..).mp (congrArg _ ?_)
        rw [← h, ← ha]
        exact congrArg (fun m => m.f k a) sq.symm
      · exact hd _ hy a (hx _ hy) y rfl
    · rintro ⟨a,rfl⟩
      exact congrArg (fun m => m.f k a) (MV.zero sq)

end ProductShape
end Cx
end OAI.NumberTheory.Transcendence


/-!
# Godement excision for data-preserving arrows

By the product descriptions, if arrows induce isomorphisms on the Godement
data, a square satisfying excision at the level of points gives a
Mayer–Vietoris sequence.
-/

noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.CxSh

variable {X : Site} {Z : Site} {Y : Site} {W : Site}
variable {A : CxSh X} {B : CxSh Z} {C : CxSh Y} {D : CxSh W}

/-- Product shape for global cochains. -/
@[implicit_reducible]
def rgShape (A : CxSh X) : Cx.ProductShape A.Rsections X.pt where
  part p i := A.godData i p
  ev := A.dataGlobal
  bijective := A.dataGlobal_bijective

/-- Product shape for cochains over any slice. -/
@[implicit_reducible]
def cochainsShape (A : CxSh X) (U : Sh X) :
    Cx.ProductShape (A.cochains U) (Σ p, U p) where
  part p i := A.godData i p.1
  ev p := A.dataEval U p.1 p.2
  bijective i := by
    constructor
    · exact fun _ _ e => A.dataEval_ext fun p x => congrFun e ⟨p,x⟩
    · intro z
      obtain ⟨a,ha⟩ := (A.dataEval_bijective U i).surjective fun p x => z ⟨p,x⟩
      exact ⟨a,funext fun p => congrFun (congrFun ha p.1) p.2⟩

namespace Arrow

variable {t : A.Arrow B} {l : A.Arrow C} {r : B.Arrow D} {b : C.Arrow D}

lemma match_rg (q) (h : ∀ i, Bijective (t.dataMap q i)) :
    A.rgShape.Match B.rgShape t.rg (t.base q) q :=
  fun i => ⟨_,h i,t.dataGlobal_rg q⟩

lemma match_cochains {U : Sh X} {V : Sh Z} (k : Sh.Piece t.base U V)
    (q : Σ p, V p) (h : ∀ i, Bijective (t.dataMap q.1 i)) :
    (A.cochainsShape U).Match (B.cochainsShape V) (t.onCochains k)
      ⟨t.base q.1, k.app q.1 q.2⟩ q :=
  fun i => ⟨_,h i,t.dataEval_onCochains k q.2⟩

lemma shortExact_rg
    (sq : r.comp t = b.comp l)
    (e : Excises r.base b.base t.base l.base)
    (ht : ∀ z i, Bijective (t.dataMap z i))
    (hl : ∀ y ∉ Set.range b.base, ∀ i, Bijective (l.dataMap y i))
    (hb : ∀ w i, Bijective (b.dataMap w i)) :
    Cx.ShortExact (Cx.prod.lift t.rg l.rg) (Cx.MV.diff r.rg b.rg) :=
  Cx.ProductShape.shortExact e (by rw [← rg_comp, ← rg_comp, sq])
    (fun z => match_rg z (ht z)) (fun y hy => match_rg y (hl y hy))
    (fun w => match_rg w (hb w))

end Arrow
end OAI.NumberTheory.Transcendence.CxSh
