module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Mark
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Track
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Monodromy and equivariant maps

For Wefts (finite étale torsors).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open Function

variable {G H R S L Ω : Type} [Group G] [Group H] [CommRing R] [CommRing S]
  [CommRing L] [Field Ω]
  {j : R →+* Ω} {i : S →+* Ω}

namespace Weft

variable (T : Weft R G)

def turn (t : Sol j T) (g : G) : Sol j T := t.comp (T.act g).toAlgHom

@[simp] lemma turn_apply (t : Sol j T) (g : G) (x) : T.turn t g x = t (T.act g x) := rfl

@[simp] lemma turn_one (t : Sol j T) : T.turn t 1 = t := Sol.ext fun _ => by simp

lemma turn_turn (t : Sol j T) (g h : G) :
    T.turn (T.turn t g) h = T.turn t (g * h) := Sol.ext fun _ => by simp

variable [IsAlgClosed Ω]

lemma bijective_turn (t : Sol j T) : Bijective (T.turn t) := T.regular t

lemma exists_rep (t : Sol j T) :
    ∃ ρ : fixes j →* G, ∀ σ x, t (T.act (ρ σ) x) = σ.val (t x) := by
  choose r hr using fun σ => (T.bijective_turn t).surjective (conjugate σ t)
  have e (σ x) : t (T.act (r σ) x) = σ.val (t x) := DFunLike.congr_fun (hr σ) x
  refine ⟨⟨⟨r, (T.bijective_turn t).injective ?_⟩,
    fun σ τ => (T.bijective_turn t).injective ?_⟩, e⟩
  · rw [turn_one, hr]; rfl
  · change T.turn t (r (σ * τ)) = T.turn t (r σ * r τ)
    rw [← turn_turn]
    exact Sol.ext fun x => by simp only [turn_apply, e]; rfl

def rep (t : Sol j T) : fixes j →* G := (T.exists_rep t).choose

lemma act_rep (t : Sol j T) (σ) (x) :
    t (T.act (T.rep t σ) x) = σ.val (t x) := (T.exists_rep t).choose_spec σ x

lemma conj_turn (t : Sol j T) (σ) (g) :
    conjugate σ (T.turn t g) = T.turn t (T.rep t σ * g) := by
  rw [← turn_turn]
  exact Sol.ext fun x => (T.act_rep t σ (T.act g x)).symm

lemma tracked (t : Sol j T) : Tracked (T.rep t) :=
  tracked_by t fun σ τ h => (T.bijective_turn t).injective
    (Sol.ext fun _ => by rw [turn_apply, turn_apply, act_rep, act_rep, h])

end Weft

variable {π : H →* G} {D : Weft R H} {T T' : Weft R G}

namespace Shuttle

variable [IsAlgClosed Ω]

lemma rep (w : Shuttle π D T) (s : Sol j D) (σ) :
    T.rep (s.comp w.hom) σ = π (D.rep s σ) := by
  apply (T.bijective_turn (s.comp w.hom)).injective
  exact Sol.ext fun _ => by
    rw [Weft.turn_apply, Weft.turn_apply, Weft.act_rep, Sol.comp_apply, Sol.comp_apply,
      ← w.act, Weft.act_rep]

variable [IsDomain R]

lemma unique (w w' : Shuttle π D T) (s : Sol j D)
    (h : ∀ x, s (w.hom x) = s (w'.hom x)) : w = w' := by
  refine Shuttle.ext (faithful (j := j) _ _ fun t => ?_)
  obtain ⟨g, rfl⟩ := (D.bijective_turn s).surjective t
  exact Sol.ext fun _ => by simp [w.act, w'.act, h]

variable [IsIntegrallyClosed R] [CharZero R]

lemma create (hj : Injective j) (s : Sol j D) (t : Sol j T)
    (h : ∀ σ, T.rep t σ = π (D.rep s σ)) :
    ∃ w : Shuttle π D T, s.comp w.hom = t := by
  let f (u) := T.turn t (π (invFun (D.turn s) u))
  have e (g) : f (D.turn s g) = T.turn t (π g) := by
    unfold f
    rw [leftInverse_invFun (D.bijective_turn s).injective]
  obtain ⟨m, hm⟩ := full hj f fun σ u => by
    obtain ⟨g, rfl⟩ := (D.bijective_turn s).surjective u
    rw [e, Weft.conj_turn, Weft.conj_turn, e, map_mul, h]
  have eq (g) :
      (D.act g).toAlgHom.comp m = m.comp (T.act (π g)).toAlgHom := by
    refine faithful (j := j) _ _ fun u => ?_
    change (D.turn u g).comp m = T.turn (u.comp m) (π g)
    obtain ⟨k, rfl⟩ := (D.bijective_turn s).surjective u
    rw [hm, hm, Weft.turn_turn, e, e, Weft.turn_turn, map_mul]
  exact ⟨⟨m, fun g => DFunLike.congr_fun (eq g)⟩, (hm s).trans (by simpa using e 1)⟩

lemma generic (A : Type) [CommRing A] [IsDomain A] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (j : A →+* Ω), Injective j :=
  let F := FractionRing A
  let Ω := AlgebraicClosure F
  ⟨Ω, _, inferInstance, (algebraMap F Ω).comp (algebraMap A F),
    (algebraMap F Ω).injective.comp (IsFractionRing.injective A F)⟩

def thenId (w : Shuttle π D T) (i : Shuttle (.id G) T T') : Shuttle π D T' where
  hom := w.hom.comp i.hom
  act _ _ := (w.act _ _).trans (congrArg w.hom (i.act _ _))

lemma induced (w : Shuttle π D T) (w' : Shuttle π D T') :
    ∃! i : Shuttle (.id G) T T', ∀ x, w.hom (i.hom x) = w'.hom x := by
  obtain ⟨Ω, _, _, j, hj⟩ := generic R
  obtain ⟨s⟩ := D.nonempty j
  obtain ⟨i, ei⟩ := create (π := .id G) hj (s.comp w.hom) (s.comp w'.hom)
    (fun _ => by rw [w.rep, w'.rep]; rfl)
  have e := unique (thenId w i) w' s (fun x => DFunLike.congr_fun ei x)
  have he (x) : w.hom (i.hom x) = w'.hom x := congrArg (fun f => f.hom x) e
  exact ⟨i, he, fun k ek => unique k i (s.comp w.hom)
    (fun x => congrArg s ((ek x).trans (he x).symm))⟩

lemma bijective (w : Shuttle (.id G) T T') : Bijective w.hom := by
  let r (T : Weft R G) : Shuttle (.id G) T T := ⟨AlgHom.id _ _, fun _ _ => rfl⟩
  obtain ⟨i, ei, -⟩ := induced w (r T)
  obtain ⟨k, ek, -⟩ := induced i (r T')
  have hw : RightInverse i.hom w.hom := ei
  have hi : RightInverse k.hom i.hom := ek
  have left : LeftInverse i.hom w.hom := by
    rintro x
    obtain ⟨y, rfl⟩ := hi.surjective x
    rw [hw]
  exact ⟨left.injective, hw.surjective⟩

end Shuttle

variable {f : R →+* S} {E : Weft S H} {P : Weft S G}

namespace Stitch

variable (F : Stitch f D E) {b : S →+* L}

def res (t : Sol b E) : Sol (b.comp f) D :=
  ⟨t.toRingHom.comp F.hom, fun r => (congrArg t (F.base r)).trans (t.commutes _)⟩

lemma bijective_res : Bijective (F.res (b := b)) :=
  (bijective_iff_existsUnique _).mpr fun s => by
    obtain ⟨t, e, u⟩ := F.univ b s
    exact ⟨t, Sol.ext e, fun t' eq => u t' fun x => DFunLike.congr_fun eq x⟩

lemma rep [IsAlgClosed Ω] (t : Sol i E) (σ) :
    D.rep (F.res t) (Subgroup.inclusion (fixes_le f rfl) σ) = E.rep t σ := by
  apply (D.bijective_turn (F.res t)).injective
  refine Sol.ext fun x => ?_
  rw [Weft.turn_apply, Weft.turn_apply, Weft.act_rep]
  exact (E.act_rep _ _ _).symm.trans (congrArg t (F.act _ _))

lemma ext [Algebra S L] {k l : E →ₐ[S] L}
    (h : ∀ x, k (F.hom x) = l (F.hom x)) : k = l :=
  Sol.equivAlgHom.symm.injective (F.bijective_res.injective (Sol.ext h))

end Stitch

namespace Shuttle

variable (FD : Stitch f D E) (FT : Stitch f T P)

lemma exists_cut (w : Shuttle π D T) :
    ∃ a : Shuttle π E P, ∀ x, a.hom (FT.hom x) = FD.hom (w.hom x) := by
  let s := FD.res (Sol.equivAlgHom.symm (AlgHom.id S E))
  obtain ⟨m, e, -⟩ := FT.univ _ (s.comp w.hom)
  let l := Sol.equivAlgHom m
  change ∀ x, l (FT.hom x) = FD.hom (w.hom x) at e
  have eq (g) : (E.act g).toAlgHom.comp l = l.comp (P.act (π g)).toAlgHom := by
    refine FT.ext fun x => ?_
    simp [e, FD.act, w.act, FT.act]
  exact ⟨⟨l, fun g => DFunLike.congr_fun (eq g)⟩, e⟩

def cut (w : Shuttle π D T) : Shuttle π E P := (w.exists_cut FD FT).choose

lemma cut_comm (w : Shuttle π D T) (x) :
    (w.cut FD FT).hom (FT.hom x) = FD.hom (w.hom x) :=
  (w.exists_cut FD FT).choose_spec x

lemma eq_cut (w : Shuttle π D T) (a : Shuttle π E P)
    (h : ∀ x, a.hom (FT.hom x) = FD.hom (w.hom x)) : a = w.cut FD FT :=
  Shuttle.ext (FT.ext fun x => (h x).trans (w.cut_comm FD FT x).symm)

lemma cut_injective [IsDomain R] [IsDomain S] :
    Injective (cut (π := π) FD FT) := by
  intro w v e
  obtain ⟨Ω, _, _, i, -⟩ := generic S
  obtain ⟨t⟩ := E.nonempty i
  refine unique w v (FD.res t) fun x => congrArg t ?_
  rw [← w.cut_comm FD FT, ← v.cut_comm FD FT, e]

lemma res_cut (w : Shuttle π D T) {b : S →+* L} (t : Sol b E) :
    FT.res (t.comp (w.cut FD FT).hom) = (FD.res t).comp w.hom :=
  Sol.ext fun x => congrArg t (w.cut_comm FD FT x)

lemma induced_cut {P' : Weft S G} (FT' : Stitch f T' P')
    (w : Shuttle π D T) (w' : Shuttle π D T')
    (k : Shuttle (.id G) T T') (h : ∀ x, w.hom (k.hom x) = w'.hom x) :
    ∀ x, (w.cut FD FT).hom ((k.cut FT FT').hom x) = (w'.cut FD FT').hom x := by
  have : (w.cut FD FT).hom.comp (k.cut FT FT').hom = (w'.cut FD FT').hom :=
    FT'.ext fun x => by rw [AlgHom.comp_apply, cut_comm, cut_comm, cut_comm, h]
  exact DFunLike.congr_fun this

end Shuttle

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
