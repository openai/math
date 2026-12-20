module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LineQuotient
import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-!
# Bundle lemmas for Newton additivity

Technicalities on short exact sequences and the pullback of sheaves.
For any projectivization, the universal quotient kernel pulls back
along a section to the kernel of the corresponding line quotient.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {X Y Z : Scheme.{0}}

namespace SheafPull

variable {f : X ⟶ Y} {g : Y ⟶ Z}
  {E E' : SheafM Y} {A B : SheafM X} {D : SheafM Z}

public lemma prod (h : SheafPull f E A) (h' : SheafPull f E' B) :
    SheafPull f (E.prod E') (A.prod B) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact ⟨u.prodMap v, fun x => (hu x).prod (hv x)⟩

public lemma equiv (e : A.Equiv B) : SheafPull (𝟙 X) A B := by
  rw [SheafPull, Scheme.Hom.map𝒪_id]
  exact ⟨(ModSh.Map.topId A).postcomp e.toHom, fun x =>
    (IsBC.iff_bijective_id (e x).toLinearMap).mpr (e x).bijective⟩

public lemma post (h : SheafPull f E A) (e : A.Equiv B) : SheafPull f E B := by
  simpa using (equiv e).comp h

public lemma same (h : SheafPull f E A) (h' : SheafPull f E B) : Nonempty (A.Equiv B) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact ⟨hu.liftEquiv hv⟩

public lemma of_comp (h : SheafPull (f ≫ g) D A) (h' : SheafPull g D E) : SheafPull f E A :=
  (pullMod f E).post ((((pullMod f E).comp h').same h).some)

public lemma line {L : Y.Line} {M : X.Line} (h : (f.lineMap L).Isomorphic M) :
    SheafPull f L.toMod M.toMod := by
  obtain ⟨a, rfl⟩ := h
  exact post ⟨_, f.map𝒪.isBC_mapLine L⟩ (LineBundle.equivOfPrincipal a rfl)

public lemma rank (h : SheafPull f E A) {n} (he : E.VBOfRank n) :
    A.VBOfRank n :=
  let ⟨_,hu⟩ := h
  fun _ => hu.isPullOn.freeAt Filter.univ_mem (he _)

public lemma vb (h : SheafPull f E A) (he : E.VB) : A.VB :=
  let ⟨_,hu⟩ := h
  hu.vb he

end SheafPull

namespace SES

variable {A B C D : SheafM X}
  {i : A.Hom B} {p : B.Hom C}

public lemma lift (h : SES i p) (f : D.Hom B) (hf : ∀ x d, p x (f x d) = 0) :
    ∃ g : D.Hom A, ∀ x d, i x (g x d) = f x d := by
  let e : A.Equiv p.ker.mod :=
    ModSh.Equiv.ofBijective (i.codRestrict p.ker h.zero) fun x =>
      ⟨fun _ _ eq => h.inj x (congrArg Subtype.val eq),
        fun y => let ⟨a,ha⟩ := (h.exact x y.1).mp y.2; ⟨a,Subtype.ext ha⟩⟩
  exact ⟨e.symm.toHom.comp (f.codRestrict p.ker hf), fun x d =>
    congrArg Subtype.val ((e x).apply_symm_apply ⟨f x d,hf x d⟩)⟩

public lemma kernel_equiv {A' B' C' : SheafM X} {i' : A'.Hom B'} {p' : B'.Hom C'}
    (h : SES i p) (h' : SES i' p') (e : B.Equiv B')
    (hf : ∀ x b, p' x (e x b) = 0 ↔ p x b = 0) :
    Nonempty (A.Equiv A') := by
  obtain ⟨g,hg⟩ := h'.lift (e.toHom.comp i)
    (fun x a => (hf x _).mpr (h.zero x a))
  change ∀ x a, i' x (g x a) = e x (i x a) at hg
  refine ⟨ModSh.Equiv.ofBijective g fun x => ⟨?_,?_⟩⟩
  · intro a b he
    apply h.inj x
    apply (e x).injective
    rw [← hg, ← hg, he]
  · intro a
    obtain ⟨b,hb⟩ := (e x).surjective (i' x a)
    obtain ⟨c,rfl⟩ := (h.exact x b).mp ((hf x _).mp (by rw [hb]; exact h'.zero x a))
    exact ⟨c, h'.inj x ((hg x c).trans hb)⟩

/-- Refinement by a filtration step in the quotient. -/
public lemma refine_right {K : SheafM X} {j : K.Hom C} {q : C.Hom D}
    (h : SES i p) (h' : SES j q) :
    ∃ (F : SheafM X) (s : F.Hom B) (a : A.Hom F) (b : F.Hom K),
      SES s (q.comp p) ∧ SES a b := by
  let s := (q.comp p).ker.subtype
  have t : SES s (q.comp p) := .ker (fun x => (h'.surj x).comp (h.surj x))
  obtain ⟨a,ha⟩ := t.lift i fun x a => (congrArg (q x) (h.zero x a)).trans (map_zero _)
  obtain ⟨b,hb⟩ := h'.lift (p.comp s) t.zero
  change ∀ x f, j x (b x f) = p x (s x f) at hb
  refine ⟨_,_,a,b,t,⟨?_,?_,?_⟩⟩
  · intro x v w e
    apply h.inj x
    rw [← ha, ← ha, e]
  · intro x f
    rw [← (h'.inj x).eq_iff, map_zero, hb, h.exact]
    simp only [Set.mem_range, ← ha, (t.inj x).eq_iff]
  · intro x k
    obtain ⟨v,hv⟩ := h.surj x (j x k)
    obtain ⟨f,rfl⟩ := (t.exact x v).mp ((congrArg (q x) hv).trans (h'.zero x k))
    exact ⟨f,h'.inj x ((hb x f).trans hv)⟩

public lemma change_quot (h : SES i p) (e : C.Equiv D) :
    SES i (e.toHom.comp p) where
  inj := h.inj
  exact x b := by
    change e x (p x b) = 0 ↔ _
    rw [map_eq_zero_iff _ (e x).injective]
    exact h.exact x b
  surj x := (e x).surjective.comp (h.surj x)

public lemma prod_left (h : SES i p) (D : SheafM X) :
    SES (i.prodMap (.id D)) (p.comp (B.fst D)) where
  inj x _ _ he := Prod.ext (h.inj x (congrArg Prod.fst he)) (congrArg (@Prod.snd (B x) _) he)
  exact x b := by
    refine ⟨fun he => ?_, by rintro ⟨a,rfl⟩; exact h.zero x a.1⟩
    obtain ⟨a,ha⟩ := (h.exact x b.1).mp he
    exact ⟨(a,b.2),Prod.ext ha rfl⟩
  surj x c := by obtain ⟨b,hb⟩ := h.surj x c; exact ⟨(b,0), hb⟩

end SES

section Section

variable {π : Y ⟶ X} {s : X ⟶ Y}

lemma equiv_retract (h : s ≫ π = 𝟙 X) (E : SheafM X) :
    ∃ e : E.Equiv (s.map𝒪.pullMod (π.map𝒪.pullMod E)),
      ∀ (t : E.Raw) (x : X), e x (t x) =
        (s.map𝒪.unitMod _).rawMap ((π.map𝒪.unitMod E).rawMap t) x := by
  have g :
      ∃ u : ModSh.Map (s ≫ π).map𝒪 E (s.map𝒪.pullMod (π.map𝒪.pullMod E)),
        u.IsBC ∧ ∀ (t : E.Raw), u.rawMap t =
          (s.map𝒪.unitMod _).rawMap ((π.map𝒪.unitMod E).rawMap t) := by
    rw [Scheme.Hom.map𝒪_comp]
    refine ⟨(s.map𝒪.unitMod _).topComp (π.map𝒪.unitMod E), ?_, fun _ => rfl⟩
    exact fun x => (s.map𝒪.isBC_unitMod _ x).comp (π.map𝒪.isBC_unitMod E _)
  rw [h, Scheme.Hom.map𝒪_id] at g
  obtain ⟨u,hu,he⟩ := g
  have hi : (ModSh.Map.topId E).IsBC := fun x => IsBC.id ..
  refine ⟨hi.liftEquiv hu, fun t x =>
    (hi.liftEquiv_apply hu x (t x)).trans (congrFun (he t) x)⟩

lemma LineQuotient.Factors.kernel {L : Y.Line} {M : X.Line} {E : SheafM X}
    {q : LineQuotient E π L} {A : SheafM X} {i : A.Hom E} {p : E.Hom M.toMod}
    (seq : SES i p) (h : q.Factors (.ofHom p seq.surj) s) :
    SheafPull s q.u.fromPull.ker.mod A := by
  obtain ⟨sec, a, _, fac⟩ := h
  obtain ⟨e, he⟩ := equiv_retract sec E
  refine (SheafPull.pullMod _ _).post (seq.kernel_equiv
    ((SES.ker q.surj).pullVB L.vb s) e ?_).some.symm
  intro x b
  obtain ⟨t,_,rfl⟩ := E.exists_regAt b
  have hi := ((s.map𝒪.mapLine L).isBC_iff_bijective_fromPull.mp
    (s.map𝒪.isBC_mapLine L) x).injective
  rw [← map_eq_zero_iff _ hi, he]
  change (s.map𝒪.mapLine L).fromPull x (s.map𝒪.pullHom q.u.fromPull x
    (s.map𝒪.unitMod _ x (π.map𝒪.unitMod E _ (t _)))) = 0 ↔ _
  rw [s.map𝒪.pullHom_unitMod, q.u.fromPull_unitMod, ModSh.Map.fromPull_unitMod]
  change s.rawMap (q.eval t) x = 0 ↔ _
  exact ((Pi.isUnit_iff.mp a.isUnit x).mul_right_eq_zero).symm.trans
    (iff_of_eq (congrArg (· = 0) (congrFun (fac t) x)))

public lemma Projectivizes.section_kernel {L : Y.Line} {E : SheafM X}
    (h : Projectivizes E π L) {n} (he : E.VBOfRank (n+1)) :
    ∃ F : SheafM Y, F.VBOfRank n ∧
      ∀ {M : X.Line} {A : SheafM X} {i : A.Hom E} {p : E.Hom M.toMod},
      SES i p → ∃ s : X ⟶ Y, s ≫ π = 𝟙 X ∧ (s.lineMap L).Isomorphic M ∧ SheafPull s F A := by
  obtain ⟨q,hq⟩ := h
  refine ⟨_, (SES.ker q.surj).rank_left (pullrk π he) (line_rank L), ?_⟩
  intro M A i p seq
  obtain ⟨s,hs⟩ := (hq _ _ _ (.ofHom p seq.surj)).exists
  exact ⟨s,hs.1,hs.iso,hs.kernel seq⟩

end Section

public lemma subsingleton_of_rank_zero {E : SheafM X} (he : E.VBOfRank 0) (x : X) :
    Subsingleton (E x) := by
  obtain ⟨b⟩ := he.exists_basis x
  exact ⟨fun _ _ => b.equivFun.injective (Subsingleton.elim _ _)⟩

public lemma exists_vb_rank (X : Scheme.{0}) (n : ℕ) : ∃ E : SheafM X, E.VBOfRank n :=
  ⟨X.𝒪.free (Fin n), X.𝒪.vbOfRank_free (by simp)⟩

public lemma SES.right_rank_zero {E F G : SheafM X} {i : E.Hom F} {p : F.Hom G}
    (h : SES i p) (hg : G.VBOfRank 0) : Nonempty (E.Equiv F) :=
  ⟨ModSh.Equiv.ofBijective i fun x =>
    ⟨h.inj x, fun y => (h.exact x y).mp ((subsingleton_of_rank_zero hg x).elim ..)⟩⟩

public lemma SES.left_rank_zero {E F G : SheafM X} {i : E.Hom F} {p : F.Hom G}
    (h : SES i p) (he : E.VBOfRank 0) : Nonempty (F.Equiv G) := by
  refine ⟨ModSh.Equiv.ofBijective p fun x => ⟨?_,h.surj x⟩⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨a,rfl⟩ := (h.exact x y).mp hy
  rw [(subsingleton_of_rank_zero he x).elim a 0, map_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
