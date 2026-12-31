module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Closed
import OAI.NumberTheory.Langlands.FundamentalCurve.Principal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally
import Mathlib.RingTheory.Localization.InvSubmonoid
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Ajar
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Tracks
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.FoldBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Terminal

/-!
# Bridge and principalization
-/

/-!
## Principalization by finite return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Sites CategoryTheory Set

variable {k : Type} [CommRing k] {D : Display k} {X : D.Test}


variable {P : D.Test → Prop}

private abbrev FT {Y : D.Test} (f : Y ⟶ X) :=
  (coeff (baseMap f)).toRingHom.FiniteType

private theorem basicFT (c : BasicCover X) (i) : FT (c.f i) := by
  let := (coeff (baseMap (c.f i))).toRingHom.toAlgebra
  change Algebra.FiniteType X.base.unop (c.Y i).base.unop
  rcases c.basic with ⟨a,_,h⟩|⟨_,h⟩
  · have : IsLocalization.Away (a i) (c.Y i).base.unop := h i
    exact IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (a i)) _
  · obtain ⟨_,⟨b⟩⟩ := h i
    have := Module.Finite.of_basis b
    infer_instance

private def shoots (X : D.Test) (P : D.Test → Prop) : Sieve (D.toTerminal.obj X) where
  arrows Y g := ∃ Z, P Z ∧ ∃ f : Z ⟶ X, Cartesian f ∧ FT f ∧
    ∃ b : Y.base ⟶ Z.base, b ≫ baseMap f = baseMap g
  downward_closed := by
    rintro _ _ _ ⟨Z,p,f,c,t,b,e⟩ h
    exact ⟨_,p,f,c,t,baseMap h ≫ b, by rw [Category.assoc,e,baseMap_comp]⟩

private theorem launch [IsSite D] (h : Locally X (fun Y _ => P Y)) :
    shoots X P ∈ (terminal k).J _ := by
  let F := D.toTerminal
  have hv : FT (𝟙 X) := by unfold FT; rw [baseMap_id]; exact .id _
  suffices (shoots X P).pullback (F.map (𝟙 X)) ∈ (terminal k).J _ by
    simpa using this
  refine h.induction (fun _ f => FT f →
    (shoots X P).pullback (F.map f) ∈ (terminal k).J _) ?_ ?_ hv
  · intro Y f v p t
    refine (terminal k).J.superset_covering ?_ ((terminal k).J.top_mem _)
    intro Z g _
    exact ⟨_,p,f,v.cartesian,t,baseMap g, by rw [baseMap_comp,F.base_map]⟩
  · intro Y f _ c ih t
    let d : BasicCover (F.obj Y) :=
      { ι := c.ι
        Y i := F.obj (c.Y i)
        f i := F.map (c.f i)
        cartesian _ := terminal_cartesian _
        basic := c.basic }
    apply d.covering.trans
    intro i
    have w := ih i (by unfold FT; rw [baseMap_comp]; exact RingHom.FiniteType.comp (basicFT c i) t)
    rw [F.map_comp,Sieve.pullback_comp] at w
    exact w

/-- The ability to principalize covering properties of tests. -/
def Prine (X : D.Test) : Prop :=
  ∀ {P : D.Test → Prop}, (∀ ⦃Y Z⦄, (Y ⟶ Z) → P Z → P Y) →
    Locally X (fun Y _ => P Y) →
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → X.base.unop),
      Ideal.span (range d) = ⊤ ∧
      ∀ i {Y} (f : Y ⟶ X), IsUnit (coeff (baseMap f) (d i)) → P Y

variable {A : Type} [CommRing A] [Algebra k A]
variable (i : X.base.unop →ₐ[k] A)

/-- Finite pieces over X return via an endomorphism of X. -/
def Rotor : Prop :=
  ∀ V : Set A, V.Finite →
    ∃ (B : Type) (_ : CommRing B) (r : X.base.unop →+* B) (j : B →+* A),
      (∀ x, j (r x) = i x) ∧ Function.Injective j ∧ V ⊆ range j ∧
      ∃ (p : B →+* X.base.unop) (f : X ⟶ X), ∀ x, p (r x) = coeff (baseMap f) x

open Ajar

private theorem points [IsSite D] (h : Locally X (fun Y _ => P Y)) (c : FppfClosed A) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧
      ∀ a ∈ s, ∃ Z, P Z ∧ ∃ f : Z ⟶ X, Cartesian f ∧ FT f ∧
        ∃ v : Z.base.unop →+* Localization.Away a, ∀ x, v (coeff (baseMap f) x) = into a (i x) := by
  let Y := terminalTest (Opposite.op (CommAlgCat.of k A))
  let g : Y ⟶ D.toTerminal.obj X := terminalArrow (CommAlgCat.ofHom i).op
  have l : Locally Y (fun _ f => shoots X P (f ≫ g)) :=
    (Locally.of_sieve (launch h) (fun _ _ x => x)).pull g
  obtain ⟨s,top,t⟩ := l.principal_finset c
  refine ⟨s,top,fun a ha => ?_⟩
  obtain ⟨Z,p,f,k,b,r,e⟩ := Locally.holds (t a ha
    (terminalArrow (toAway (CommAlgCat.of k A) a).op) (toAway_unit _ _))
  exact ⟨Z,p,f,k,b,(coeff r).toRingHom,fun x => congrArg (fun f => coeff f x) e⟩

private theorem readback {Y Z : D.Test} {f : Z ⟶ X} (c : Cartesian f)
    (g : Y ⟶ X) (w : Z.base.unop →+* Y.base.unop)
    (sq : ∀ x, w (coeff (baseMap f) x) = coeff (baseMap g) x) :
    Nonempty (Y ⟶ Z) := by
  let b : Z.base.unop →ₐ[k] Y.base.unop := {
    w with
    commutes' := fun x => by
      simpa using sq (algebraMap k X.base.unop x)
  }
  obtain ⟨t,_⟩ := c g (CommAlgCat.ofHom b).op (Quiver.Hom.unop_inj (by ext x; exact (sq x).symm))
  exact ⟨t⟩

theorem prine_of_rotor [IsSite D] (h : Rotor i) (c : FppfClosed A) : Prine X := by
  classical
  intro P stable loc
  obtain ⟨s,top,m⟩ := points i loc c
  choose Z p f cart ft v sq using fun a : s => m a.val a.property
  choose V fin fac using fun a => Ajar.descend _ (ft a) i.toRingHom _ _ (sq a)
  obtain ⟨u,eq⟩ := Ideal.mem_span_range_iff_exists_fun.mp (show
    1 ∈ Ideal.span (range (Subtype.val : s → A)) by rw [Subtype.range_val,top]; trivial)
  obtain ⟨B,_,r,j,e,inj,t,l,g,w⟩ := h _
    ((s.finite_toSet.union (finite_range u)).union (finite_iUnion fin))
  choose d jd using fun a : s => t (.inl (.inl a.property))
  choose q jq using fun a => t (.inl (.inr (mem_range_self (f := u) a)))
  have cover : ∑ a, q a * d a = 1 :=
    inj (by simp only [map_sum,map_mul,jq,jd,map_one]; exact eq)
  refine ⟨s,inferInstance,fun a => l (d a),(Ideal.eq_top_iff_one _).mpr ?_, ?_⟩
  · exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun a => l (q a),
      by simpa using congrArg l cover⟩
  · intro a Y k hk
    obtain ⟨b,n⟩ := fac a r j e inj (fun _ m => t (.inr (mem_iUnion.mpr ⟨a,m⟩))) _ (jd a)
    change ∀ x, b ((coeff (baseMap (f a))) x) = _ at n
    obtain ⟨ar⟩ := readback (cart a) (k ≫ g)
      ((lift (f := (coeff (baseMap k)).toRingHom.comp l) hk).comp b)
      (fun x => by rw [RingHom.comp_apply,n,lift_into,RingHom.comp_apply,w,baseMap_comp]; rfl)
    exact stable ar (p a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

end
end

/-!
## Row chart in a display
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Sites CategoryTheory Shadow
open PrimeSpectrum Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W} {N : Type} {m : N → Model k P}
variable {D : Stage m} {E : Display k}

abbrev makeTop (D : Stage m) (E : Display k)
    (obj : E.Obj (Opposite.op (CommAlgCat.of k D.Chart))) : E.Test := ⟨_,obj⟩

/-- Realization of the chart in a display. -/
structure Bridge (D : Stage m) (E : Display k) where
  obj : E.Obj (Opposite.op (CommAlgCat.of k D.Chart))
  row : D.Rows → (makeTop D E obj ⟶ makeTop D E obj)
  cart (p) : Cartesian (row p)
  map (p) : coeff (baseMap (row p)) = D.rowMap p
  one : row 1 = 𝟙 _
  mul (p q) : row (p*q) = row p ≫ row q
  chart : RowChart row

namespace Bridge
variable (b : Bridge D E)

abbrev X := makeTop D E b.obj

theorem lift {f : D.Chart →ₐ[k] D.Chart} {p q : D.Rows}
    (h : ∀ x, f (D.rowMap p x) = D.rowMap q x) :
    ∃ g : b.X ⟶ b.X, coeff (baseMap g) = f ∧ g ≫ b.row p = b.row q := by
  obtain ⟨g,⟨e,t⟩,_⟩ := b.cart p (b.row q) (CommAlgCat.ofHom f).op
    (Quiver.Hom.unop_inj (by
      ext x : 2
      change coeff (baseMap (b.row q)) x = f (coeff (baseMap (b.row p)) x)
      rw [b.map,b.map,h]))
  exact ⟨g, by rw [t]; rfl, e⟩

theorem lift_fold (f : D.Fold) : ∃ g : b.X ⟶ b.X, coeff (baseMap g) = f.map := by
  obtain ⟨p,q,h⟩ := f.compare
  obtain ⟨g,e,_⟩ := b.lift h
  exact ⟨g,e⟩

theorem prine [IsSite E] (close : D.CanClose) {ok} (merges : D.Merges ok) :
    Prine b.X := by
  obtain ⟨_,A,_,c⟩ := close ⊥
  refine prine_of_rotor A.incl ?_ c
  intro V fin
  choose s t using fun x : V => A.cover x.val
  let S : Set P.I := ⋃ x, ↑(s x)
  have : Countable V := fin.countable
  have ct : S.Countable := countable_iUnion (fun _ => Finset.countable_toSet _)
  obtain ⟨f,_,_,_,_,r⟩ := merges.return_ A S ∅ (ct_le ct)
    (ct_lt countable_empty) (disjoint_empty _)
  obtain ⟨g,h⟩ := b.lift_fold f
  refine ⟨_,_,(A.cut S).incl.toRingHom,
    (Stage.State.inclusion (A.cut_le S)).toRingHom, fun _ => rfl,
    fun _ _ e => Subtype.ext (congrArg A.values e), ?_,
    r.map.toRingHom,g,fun _ => by rw [h]; rfl⟩
  intro x hx
  let z : V := ⟨x,hx⟩
  exact ⟨⟨_, A.mem_cut x.property ⟨s z,(fun _ m => mem_iUnion.mpr ⟨z,m⟩),t z⟩⟩,rfl⟩

end Bridge
end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

end
end
