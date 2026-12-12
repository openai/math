module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exact
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
import OAI.NumberTheory.Transcendence.MixedTate.AV.LocalExtension

/-!
# Pushforward of extensions

Pushing out an extension by a new kernel is categorical and yields
a new extension. On local points it is just the pushout in abelian
groups, and using LocalExtension we obtain an actual algebraic group.
-/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Extension

variable {S : Scheme.{0}} {G H K G' H' : AGp S}
    {i : G ⟶ H} {p : H ⟶ K}
    {i' : G' ⟶ H'} {p' : H' ⟶ K}

namespace Push

variable (h : Extension i p) (f : G ⟶ G')
    {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R}

abbrev rel (i : G ⟶ H) (f : G ⟶ G') (s : S.pt R) :=
  ((pair i (-f)).pt s).range

abbrev Q (i : G ⟶ H) (f : G ⟶ G') (s : S.pt R) :=
  (H.prod G').pt s ⧸ rel i f s

abbrev q (i : G ⟶ H) (f : G ⟶ G') (s : S.pt R) :=
  QuotientAddGroup.mk' (rel i f s)

def a (i : G ⟶ H) (f : G ⟶ G') (s : S.pt R) : H.pt s →+ Q i f s :=
  (q i f s).comp ((inl H G').pt s)

def b (i : G ⟶ H) (f : G ⟶ G') (s : S.pt R) : G'.pt s →+ Q i f s :=
  (q i f s).comp ((inr H G').pt s)

def π (s : S.pt R) : Q i f s →+ K.pt s :=
  QuotientAddGroup.lift _ ((fst H G' ≫ p).pt s) (by
    rintro _ ⟨x, rfl⟩
    simp [h.zero_pt])

lemma π_a (x : H.pt s) : π h f s (a i f s x) = p.pt s x :=
  congr_pt (show inl H G' ≫ fst H G' ≫ p = p by simp) x

lemma π_b (x : G'.pt s) : π h f s (b i f s x) = 0 :=
  congr_pt (show inr H G' ≫ fst H G' ≫ p = 0 by simp) x

lemma comm (i : G ⟶ H) (x : G.pt s) :
    a i f s (i.pt s x) = b i f s (f.pt s x) :=
  QuotientAddGroup.eq_iff_sub_mem.mpr ⟨x, prod_pt_ext (by simp) (by simp)⟩

include h in
lemma inj (s : S.pt R) : Function.Injective (b i f s) := by
  refine (injective_iff_map_eq_zero _).mpr fun y e => ?_
  obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
  obtain rfl : x = 0 := h.inj s (by simpa using congrArg ((fst H G').pt s) hx)
  simpa using congrArg ((snd H G').pt s) hx.symm

lemma exact (s : S.pt R) : Function.Exact (b i f s) (π h f s) := by
  intro z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    obtain ⟨y, hy⟩ := (h.exact s ((fst H G').pt s x)).mp hz
    refine ⟨(snd H G').pt s x + f.pt s y, Eq.symm ?_⟩
    exact QuotientAddGroup.eq_iff_sub_mem.mpr
      ⟨y, prod_pt_ext (by simp [hy]) (by simp)⟩
  · rintro ⟨_, rfl⟩; apply π_b

def mapQ (i : G ⟶ H) (f : G ⟶ G') (φ : R →+* R') :
    Q i f s →+ Q i f (s.map φ) :=
  QuotientAddGroup.map _ _ ((H.prod G').map φ rfl) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (pair i (-f)).naturality φ rfl x⟩)

lemma map_a (i : G ⟶ H) (φ : R →+* R') (x : H.pt s) :
    a i f _ (H.map φ rfl x) = mapQ i f φ (a i f s x) :=
  congrArg (q i f _) ((inl H G').naturality φ rfl x)

def push : LocalExtension G' K where
  pt s := Q i f s
  map := mapQ i f
  ι s := b i f s
  π s := π h f s
  ι_map φ x := congrArg (q i f _) ((inr H G').naturality φ rfl x)
  π_map φ z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    exact (fst H G' ≫ p).naturality φ rfl x
  inj := inj h f
  exact := exact h f

lemma sections [IsLocallyNoetherian S] : (push h f).HasSections := by
  intro x
  obtain ⟨U, hx, σ, hσ⟩ := h.exists_section x
  refine ⟨U, hx, ⟨⟨fun y => a i f _ (H.run σ y), ?_, ?_⟩⟩⟩
  · intros; rw [run_map]; exact map_a ..
  · intro R _ _ s y
    change K.rawEquiv _ (π h f _ (a i f _ _)) = _
    rw [π_a, ← run_comp_alg, hσ, raw_run]

end Push

/-- Extend to a diagram of extensions. -/
public lemma exists_push [IsLocallyNoetherian S] (h : Extension i p) (f : G ⟶ G') :
    ∃ (H' : AGp S) (i' : G' ⟶ H') (p' : H' ⟶ K) (g : H ⟶ H'),
      Extension i' p' ∧ i ≫ g = f ≫ i' ∧ g ≫ p' = p := by
  obtain ⟨M⟩ := (Push.push h f).representable (Push.sections h f)
  obtain ⟨g, hg⟩ := M.toModel.exists_to (G := H) (fun s => Push.a i f s)
    (fun _ _ => Push.map_a ..)
  refine ⟨_, _, _, g, M.seq, Hom.ext_local ?_, Hom.ext_local ?_⟩
  · intro R _ _ s x
    apply M.coord.injective
    simp only [comp_pt, AddMonoidHom.comp_apply, hg, M.coord_i]
    exact Push.comm ..
  · intro R _ _ s x
    rw [comp_pt, AddMonoidHom.comp_apply, M.p_pt, hg]
    exact Push.π_a h f x

variable (h : Extension i p) (h' : Extension i' p')
    {f : G ⟶ G'} {g : H ⟶ H'}
    (h₁ : i ≫ g = f ≫ i') (h₂ : g ≫ p' = p)

include h h' h₁ h₂

/-- For a diagram of extensions over one group, on local points
`H'` is exactly the pushout of `i` and `f`. -/
public lemma push_seq : Extension (pair i (-f)) (copair g i') where
  inj s x y e := h.inj s (by simpa using congrArg ((fst H G').pt s) e)
  exact s z := by
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := (h.exact s ((fst H G').pt s z)).mp (by
        rw [← h₂]
        simpa [h'.zero_pt] using congrArg (p'.pt s) hz)
      refine ⟨x, prod_pt_ext (by simp [hx]) ?_⟩
      apply h'.inj s
      simp
      rw [neg_eq_iff_add_eq_zero,
        ← show g.pt s (i.pt s x) = i'.pt s (f.pt s x) from congr_pt h₁ x, hx]
      exact hz
    · rintro ⟨x, rfl⟩
      exact congr_pt (show pair i (-f) ≫ copair g i' = 0 by simp [pair_copair, h₁]) x
  surj s y := by
    obtain ⟨x, hx⟩ := h.surj s (p'.pt s y)
    rw [← h₂] at hx
    obtain ⟨b, hb⟩ := (h'.exact s (y - g.pt s x)).mp (by
      rw [map_sub, sub_eq_zero]
      exact hx.symm)
    exact ⟨pairPt x b, by simp [hb]⟩

/-- The first square in a diagram of extensions over one group
is a pushout. -/
public lemma isPushout [IsLocallyNoetherian S] :
    IsPushout i f g i' := by
  have e := h.push_seq h' h₁ h₂
  refine .mk' h₁ ?_ ?_
  · intro _ _ _ a b
    have := e.epi
    rw [← cancel_epi (copair g i')]
    exact coprod_ext (by simp [a]) (by simp [b])
  · intro _ a b w
    obtain ⟨l, hl⟩ := e.exists_desc (copair a b) (by simp [pair_copair, w])
    refine ⟨l, ?_, ?_⟩
    · simpa using congrArg (inl H G' ≫ ·) hl
    · simpa using congrArg (inr H G' ≫ ·) hl

/-- It is also a pullback. -/
public lemma isPullback_of_same_base :
    IsPullback i f g i' := by
  refine isPullback_of_local h₁ (fun e _ => h.inj _ e) ?_
  intro R _ _ s x y e
  obtain ⟨z, rfl⟩ := (h.exact s x).mp (by
    rw [← h₂, comp_pt, AddMonoidHom.comp_apply, e, h'.zero_pt])
  exact ⟨z, rfl, h'.inj s ((congr_pt h₁ z).symm.trans e)⟩

end OAI.NumberTheory.Transcendence.AGp.Extension
