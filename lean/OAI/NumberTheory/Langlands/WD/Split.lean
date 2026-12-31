module

public import OAI.NumberTheory.Langlands.WD.StringGrade

/-!
# String splittings via lifts of primitive quotients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {A B C : WD k W} {m b : ℕ}

open Function

/-- The primitive quotient in degree m has a Weil-equivariant lift to
potential heads. -/
def HasLift (A : WD k W) (m : ℕ) : Prop :=
  ∃ s : (A.top m).Hom (A.kerPowRep (m+1)), ∀ x, A.mkTop m (s x) = x

section

theorem Hom.mkTop_map (p : A.Hom B) (x : A.kerPowRep (m+1)) :
    B.mkTop m (p.mapKerPow _ x) = p.mapTop m (A.mkTop m x) :=
  (p.mapTop_apply x).symm

theorem hasLift_of_dim (h : (A.top m).dim = 0) : A.HasLift m :=
  have := (A.top m).dim_eq_zero_iff.mp h
  ⟨0, fun _ => Subsingleton.elim ..⟩

theorem hasLift_zero (m : ℕ) : (0 : WD k W).HasLift m :=
  hasLift_of_dim (dim_top_large _ (by simp))

theorem hasLift_string (X : FRep k W) (hx : X.OpenKer) (n m : ℕ) :
    (string X hx n).HasLift m := by
  obtain rfl | h := eq_or_ne n m
  · let e := (headTop X hx n).ofBijective (headTop_bijective X hx n)
    exact ⟨(headKer X hx n).comp e.symm.toIntertwiningMap, fun x => e.apply_symm_apply x⟩
  · exact hasLift_of_dim ((FRep.iso_zero_iff _).mp (top_string_of_ne X hx n (Ne.symm h)))

/-- Lift a map on primitive quotients which factors through a pair with lifts. -/
theorem HasLift.factor (h : B.HasLift m) (i : A.Hom B) (p : B.Hom C) :
    ∃ s : (A.top m).Hom (C.kerPowRep (m+1)),
      ∀ x, C.mkTop m (s x) = (p.comp i).mapTop m x := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(p.mapKerPow _).comp (s.comp (i.mapTop m)), fun x => ?_⟩
  change C.mkTop m (p.mapKerPow _ (s (i.mapTop m x))) = _
  rw [Hom.mkTop_map, hs, Hom.mapTop_comp]; rfl

theorem HasLift.retract (h : B.HasLift m) (i : A.Hom B) (p : B.Hom A)
    (he : LeftInverse p i) : A.HasLift m := by
  obtain ⟨s, hs⟩ := h.factor i p
  rw [show p.comp i = Hom.id A from Hom.ext he, Hom.mapTop_id] at hs
  exact ⟨s,hs⟩

theorem Iso.hasLift_iff (h : A.Iso B) : A.HasLift m ↔ B.HasLift m := by
  obtain ⟨e⟩ := h
  exact ⟨fun h => h.retract e.symm.toHom e.toHom e.apply_symm_apply,
    fun h => h.retract e.toHom e.symm.toHom e.symm_apply_apply⟩

theorem hasLift_prod_iff :
    (A.prod B).HasLift m ↔ A.HasLift m ∧ B.HasLift m := by
  constructor
  · exact fun h =>
      ⟨h.retract (A.inl B) (A.fst B) (fun _ => rfl),
       h.retract (A.inr B) (A.snd B) (fun _ => rfl)⟩
  rintro ⟨ha, hb⟩
  obtain ⟨s, hs⟩ := ha.factor (A.fst B) (A.inl B)
  obtain ⟨t, ht⟩ := hb.factor (A.snd B) (A.inr B)
  refine ⟨s + t, fun x => ?_⟩
  have h : (A.inl B).comp (A.fst B) + (A.inr B).comp (A.snd B) = Hom.id _ := by
    ext y; exact Prod.ext (add_zero y.1) (zero_add y.2)
  have e := congrArg (Hom.mapTop · m) h
  rw [Hom.mapTop_add, Hom.mapTop_id] at e
  change (A.prod B).mkTop m (s x + t x) = x
  rw [map_add, hs, ht]
  exact DFunLike.congr_fun e x

theorem hasLift_pi_iff {ι : Type} [Finite ι] (X : ι → WD k W) :
    (pi X).HasLift m ↔ ∀ i, (X i).HasLift m :=
  pi_iff X (HasLift · m) Iso.hasLift_iff (hasLift_zero m) (fun _ _ => hasLift_prod_iff)

theorem Split.hasLift (h : A.Split) (m : ℕ) : A.HasLift m := by
  unfold Split model at h
  rw [h.hasLift_iff, hasLift_pi_iff]
  exact fun _ => hasLift_string ..

end

section

/-- Map from the string model specified by generators. -/
def modelHom (b : ℕ) (g : ∀ m, (A.top m).Hom (B.kerPowRep (m+1))) :
    (A.model b).Hom B :=
  Hom.copi fun i : Fin b =>
    fromString _ _ _ _ ((B.r.subtype _).comp (g i)) (fun x => (g i x).property)

/-- Generators in the string model. -/
def modelHead (A : WD k W) (i : Fin b) :
    (A.top i).Hom (A.model b).r :=
  (single (fun j : Fin b => string (A.top j) (A.openKer_top j) j) i).r.comp
    (head (A.top i) (A.openKer_top i) i)

theorem modelHom_head (g : ∀ m, (A.top m).Hom (B.kerPowRep (m+1)))
    (i : Fin b) (x : A.top i) :
    modelHom b g (A.modelHead i x) = (g i x).val := by
  unfold modelHom
  have h : A.modelHead i x =
      single (fun j : Fin b => string (A.top j) (A.openKer_top j) j) i
        (gen (A.top i) (A.openKer_top i) i 0 x) := rfl
  rw [h]
  unfold model
  erw [Hom.copi_apply_single, fromString_head]
  rfl

end

/-- A simultaneous choice of lifts. -/
structure Lifts (A : WD k W) where
  s (m : ℕ) : (A.top m).Hom (A.kerPowRep (m+1))
  spec (m : ℕ) (x : A.top m) : A.mkTop m (s m x) = x

namespace Lifts

variable (l : A.Lifts)

theorem modelHom_bijective (hb : A.N ^ b = 0) : Bijective (modelHom b l.s) := by
  refine (modelHom b l.s).bijective_of_surjective ?_ (A.dim_model hb).le
  refine (modelHom b l.s).surjective_of_span hb fun m hm x => ?_
  exact ⟨l.s m x, ⟨_, modelHom_head l.s (b := b) ⟨m, hm⟩ x⟩, l.spec m x⟩

/-- The associated isomorphism from the model. -/
def equiv (hb : A.N ^ b = 0) : (A.model b).Equiv A :=
  Equiv.ofBijective _ (l.modelHom_bijective hb)

theorem equiv_head (hb : A.N ^ b = 0) (i : Fin b) (x : A.top i) :
    l.equiv hb (A.modelHead i x) = (l.s i x).val :=
  modelHom_head _ _ _

theorem split (l : A.Lifts) : A.Split :=
  (l.equiv A.N_pow_dim).iso.symm

theorem span (T : Submodule k A) (hT : ∀ x ∈ T, A.N x ∈ T)
    (h : ∀ m x, (l.s m x).val ∈ T) : T = ⊤ :=
  A.span_top A.N_pow_dim T hT fun m _ x => ⟨_, h m x, l.spec m x⟩

theorem hom_ext {f g : A.Hom B} (h : ∀ m x, f (l.s m x).val = g (l.s m x).val) :
    f = g := by
  let T := LinearMap.ker (f.toLinearMap - g.toLinearMap)
  have ht {x} : x ∈ T ↔ f x = g x := sub_eq_zero
  have ht' : T = ⊤ :=
    l.span _ (fun _ hx => ht.mpr (by rw [f.map_N, g.map_N, ht.mp hx]))
      (fun m x => ht.mpr (h m x))
  exact Hom.ext fun x => ht.mp (by rw [ht']; trivial)

/-- The lifts freely generate subject to string length relations. -/
theorem existsUnique_hom (g : ∀ m, (A.top m).Hom (B.kerPowRep (m+1))) :
    ∃! f : A.Hom B, ∀ m x, f (l.s m x).val = (g m x).val := by
  let e := l.equiv A.N_pow_dim
  let f := (modelHom A.r.dim g).comp e.symm.toHom
  have hf (m : ℕ) (x : A.top m) : f (l.s m x).val = (g m x).val := by
    rcases lt_or_ge m A.r.dim with hm | hm
    · rw [← l.equiv_head A.N_pow_dim (i := ⟨m,hm⟩) x]
      change modelHom _ g (e.symm (e _)) = _
      rw [e.symm_apply_apply, modelHom_head]
    · have := (A.top m).dim_eq_zero_iff.mp (A.dim_top_large hm)
      rw [Subsingleton.elim x 0, map_zero, map_zero]
      exact map_zero f
  exact ⟨f, hf, fun _ h => l.hom_ext fun m x => (h m x).trans (hf m x).symm⟩

theorem mapTop_eq (f : A.Hom B) (m : ℕ) (x : A.top m) :
    f.mapTop m x = B.mkTop m (f.mapKerPow _ (l.s m x)) := by
  rw [f.mkTop_map, l.spec]

end Lifts

theorem nonempty_lifts (h : ∀ m, A.HasLift m) : Nonempty A.Lifts := by
  unfold HasLift at h
  choose s hs using h
  exact ⟨⟨s,hs⟩⟩

theorem Split.lifts (h : A.Split) : Nonempty A.Lifts :=
  nonempty_lifts h.hasLift

theorem split_iff : A.Split ↔ ∀ m, A.HasLift m :=
  ⟨Split.hasLift, fun h => (nonempty_lifts h).elim Lifts.split⟩

theorem split_iff_lifts : A.Split ↔ Nonempty A.Lifts :=
  ⟨Split.lifts, fun h => h.elim Lifts.split⟩

theorem Split.retract (h : B.Split) (i : A.Hom B) (p : B.Hom A)
    (he : LeftInverse p i) : A.Split :=
  split_iff.mpr fun m => (h.hasLift m).retract i p he

theorem Iso.split_iff (h : A.Iso B) : A.Split ↔ B.Split := by
  rw [WD.split_iff, WD.split_iff]
  exact forall_congr' fun _ => h.hasLift_iff

theorem split_prod_iff : (A.prod B).Split ↔ A.Split ∧ B.Split := by
  simp only [split_iff, hasLift_prod_iff, forall_and]

theorem split_string (X : FRep k W) (hx : X.OpenKer) (m : ℕ) : (string X hx m).Split :=
  split_iff.mpr (hasLift_string X hx m)

theorem split_of_N_eq_zero (h : A.N = 0) : A.Split :=
  (A.iso_string_zero h).split_iff.mpr (split_string ..)

@[simp] theorem split_zero : (0 : WD k W).Split := split_of_N_eq_zero rfl

@[simp] theorem split_one : (1 : WD k W).Split := split_of_N_eq_zero rfl

theorem split_pi_iff {ι : Type} [Finite ι] (X : ι → WD k W) :
    (pi X).Split ↔ ∀ i, (X i).Split :=
  pi_iff X Split Iso.split_iff split_zero (fun _ _ => split_prod_iff)

theorem split_model (D : WD k W) (n : ℕ) : (D.model n).Split :=
  (split_pi_iff _).mpr fun _ => split_string ..

theorem split_iff_model (hn : A.N ^ b = 0) :
    A.Split ↔ A.Iso (A.model b) :=
  ⟨fun h => Iso.trans h (A.iso_model A.N_pow_dim hn),
    fun h => h.split_iff.mpr (split_model ..)⟩

namespace Split

theorem iso_model (h : A.Split) (hn : A.N ^ b = 0) : A.Iso (A.model b) :=
  (split_iff_model hn).mp h

theorem mapTop_surjective (ha : A.Split) (hb : B.Split)
    (g : ∀ m, (A.top m).Hom (B.top m)) :
    ∃ f : A.Hom B, ∀ m, f.mapTop m = g m := by
  obtain ⟨l⟩ := ha.lifts
  obtain ⟨r⟩ := hb.lifts
  obtain ⟨f, hf, _⟩ := l.existsUnique_hom fun m => (r.s m).comp (g m)
  refine ⟨f, fun m => DFunLike.ext _ _ fun x => ?_⟩
  have hs : f.mapKerPow _ (l.s m x) = r.s m (g m x) := Subtype.ext (hf m x)
  rw [l.mapTop_eq f, hs, r.spec]

theorem iso_iff_top (ha : A.Split) (hb : B.Split) :
    A.Iso B ↔ ∀ m, (A.top m).Iso (B.top m) := by
  refine ⟨Iso.top, fun h => ?_⟩
  let n := max A.r.dim B.r.dim
  exact (ha.iso_model (A.N_pow_large (le_max_left ..))).trans
    ((iso_model_of_top h n).trans (hb.iso_model (B.N_pow_large (le_max_right ..))).symm)

theorem iso_iff_gr (ha : A.Split) (hb : B.Split) :
    A.Iso B ↔ ∀ j, (A.gr j).Iso (B.gr j) :=
  (ha.iso_iff_top hb).trans (iso_top_iff_iso_gr ..)

end Split

end OAI.NumberTheory.Langlands.WD
