module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Split

/-!
# Strictness and induced filtrations

Standard consequences of Deligne splitting.

* A (semi)linear map preserving three opposed filtrations is automatically
  strict for each filtration (`TripleMap.strictW`, etc.).
* For a subspace, the induced filtrations are opposed iff the quotient
  filtrations are opposed iff the subspace is homogeneous for both of the
  Deligne splittings (`TripleGraded`).
* This is the case in particular for kernels and images of morphisms,
  and for the weight steps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Function DirectSum

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {W F G : ℤ → Submodule ℂ V} {W' F' G' : ℤ → Submodule ℂ V'}
variable {σ : ℂ →+* ℂ} [RingHomSurjective σ]
variable {f : V →ₛₗ[σ] V'}

/-- A map respecting three filtrations. -/
structure TripleMap
    (W F G : ℤ → Submodule ℂ V) (W' F' G' : ℤ → Submodule ℂ V')
    (f : V →ₛₗ[σ] V') : Prop where
  mapW (n) : (W n).map f ≤ W' n
  mapF (p) : (F p).map f ≤ F' p
  mapG (q) : (G q).map f ≤ G' q

/-- A subspace homogeneous for both Deligne splittings. -/
structure TripleGraded (W F G : ℤ → Submodule ℂ V) (S : Submodule ℂ V) : Prop where
  graded : GradedSub (delignePiece W F G) S
  other : GradedSub (delignePiece W G F) S

namespace TripleMap

lemma pull (W' F' G' : ℤ → Submodule ℂ V') (f : V →ₛₗ[σ] V') :
    TripleMap (fun n => (W' n).comap f) (fun p => (F' p).comap f) (fun q => (G' q).comap f)
      W' F' G' f :=
  ⟨fun _ => Submodule.map_comap_le _ _, fun _ => Submodule.map_comap_le _ _,
    fun _ => Submodule.map_comap_le _ _⟩

lemma push (W F G : ℤ → Submodule ℂ V) (f : V →ₛₗ[σ] V') :
    TripleMap W F G (fun n => (W n).map f) (fun p => (F p).map f) (fun q => (G q).map f) f :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩

variable (hf : TripleMap W F G W' F' G' f)
include hf

lemma swap : TripleMap W G F W' G' F' f := ⟨hf.mapW, hf.mapG, hf.mapF⟩

lemma map_piece (i) :
    (delignePiece W F G i).map f ≤ delignePiece W' F' G' i :=
  map_delignePiece_le f hf.mapW hf.mapF hf.mapG i

lemma map_column (p) :
    (deligneColumn W F G p).map f ≤ deligneColumn W' F' G' p :=
  map_deligneColumn_le f hf.mapW hf.mapF hf.mapG p

lemma image_graded {S} (hS : TripleGraded W F G S) :
    TripleGraded W' F' G' (S.map f) :=
  ⟨hS.graded.map hf.map_piece, hS.other.map hf.swap.map_piece⟩

variable (h : IsOpposed W F G) (h' : IsOpposed W' F' G')
include h

lemma range_graded : TripleGraded W' F' G' (LinearMap.range f) :=
  ⟨h.internal.gradedSub_range hf.map_piece,
    h.swap.internal.gradedSub_range hf.swap.map_piece⟩

include h'

lemma preimage_graded {S} (hS : TripleGraded W' F' G' S) :
    TripleGraded W F G (S.comap f) :=
  ⟨h.internal.gradedSub_comap h'.internal hf.map_piece hS.graded,
    h.swap.internal.gradedSub_comap h'.swap.internal hf.swap.map_piece hS.other⟩

lemma ker_graded : TripleGraded W F G (LinearMap.ker f) :=
  ⟨h.internal.gradedSub_ker h'.internal hf.map_piece,
    h.swap.internal.gradedSub_ker h'.swap.internal hf.swap.map_piece⟩

lemma strict_piece (i) :
    (delignePiece W F G i).map f = LinearMap.range f ⊓ delignePiece W' F' G' i :=
  h.internal.strict h'.internal hf.map_piece i

lemma strict_column (p) :
    (deligneColumn W F G p).map f = LinearMap.range f ⊓ deligneColumn W' F' G' p :=
  h.internal_column.strict h'.internal_column hf.map_column p

lemma strictWF (n p) :
    (W n ⊓ F p).map f = LinearMap.range f ⊓ (W' n ⊓ F' p) := by
  rw [h.inf_eq_part, h'.inf_eq_part]
  exact h.internal.strict_part h'.internal hf.map_piece _

lemma strict_piece_inj (hinj : Injective f) (i) :
    (delignePiece W' F' G' i).comap f = delignePiece W F G i := by
  apply Submodule.map_injective_of_injective hinj
  rw [Submodule.map_comap_eq, hf.strict_piece h h']

lemma strict_piece_surj (hsurj : Surjective f) (i) :
    (delignePiece W F G i).map f = delignePiece W' F' G' i := by
  rw [hf.strict_piece h h', LinearMap.range_eq_top.mpr hsurj, top_inf_eq]

lemma strictW (n) : (W n).map f = LinearMap.range f ⊓ W' n := by
  rw [h.W_eq_part, h'.W_eq_part]
  exact h.internal.strict_part h'.internal hf.map_piece _

lemma strictW_inj (hinj : Injective f) (n) : (W' n).comap f = W n := by
  apply Submodule.map_injective_of_injective hinj
  rw [Submodule.map_comap_eq, hf.strictW h h']

lemma strictW_surj (hsurj : Surjective f) (n) : (W n).map f = W' n := by
  rw [hf.strictW h h', LinearMap.range_eq_top.mpr hsurj, top_inf_eq]

lemma strictF (n) : (F n).map f = LinearMap.range f ⊓ F' n := by
  rw [h.F_eq_part, h'.F_eq_part]
  exact h.internal.strict_part h'.internal hf.map_piece _

lemma strictF_inj (hinj : Injective f) (n) : (F' n).comap f = F n := by
  apply Submodule.map_injective_of_injective hinj
  rw [Submodule.map_comap_eq, hf.strictF h h']

lemma strictF_surj (hsurj : Surjective f) (n) : (F n).map f = F' n := by
  rw [hf.strictF h h', LinearMap.range_eq_top.mpr hsurj, top_inf_eq]

lemma strictG (n) : (G n).map f = LinearMap.range f ⊓ G' n :=
  hf.swap.strictF h.swap h'.swap n

lemma strictG_inj (hinj : Injective f) (n) : (G' n).comap f = G n := by
  apply Submodule.map_injective_of_injective hinj
  rw [Submodule.map_comap_eq, hf.strictG h h']

lemma strictG_surj (hsurj : Surjective f) (n) : (G n).map f = G' n := by
  rw [hf.strictG h h', LinearMap.range_eq_top.mpr hsurj, top_inf_eq]

lemma map_inf (n p) :
    (W n ⊓ F p).map f = (W n).map f ⊓ (F p).map f := by
  rw [hf.strictWF h h', hf.strictW h h', hf.strictF h h',
    inf_inf_inf_comm, inf_idem]

lemma proj_natural (i x) :
    h'.internal.proj i (f x) = f (h.internal.proj i x) :=
  h.internal.proj_natural h'.internal hf.map_piece i x

lemma column_proj_natural (p x) :
    h'.internal_column.proj p (f x) = f (h.internal_column.proj p x) :=
  h.internal_column.proj_natural h'.internal_column hf.map_column p x

end TripleMap

namespace TripleGraded

variable {S T : Submodule ℂ V} {ι : Type*} {U : ι → Submodule ℂ V}

lemma swap (hS : TripleGraded W F G S) : TripleGraded W G F S := ⟨hS.other, hS.graded⟩

lemma bot (W F G : ℤ → Submodule ℂ V) : TripleGraded W F G ⊥ := ⟨.bot _, .bot _⟩

lemma sup (hS : TripleGraded W F G S) (hT : TripleGraded W F G T) :
    TripleGraded W F G (S ⊔ T) :=
  ⟨hS.graded.sup hT.graded, hS.other.sup hT.other⟩

lemma iSup (hU : ∀ i, TripleGraded W F G (U i)) : TripleGraded W F G (⨆ i, U i) :=
  ⟨.iSup (fun i => (hU i).graded), .iSup (fun i => (hU i).other)⟩

variable (h : IsOpposed W F G)
include h

lemma top : TripleGraded W F G ⊤ :=
  ⟨h.internal.gradedSub_top, h.swap.internal.gradedSub_top⟩

lemma inf (hS : TripleGraded W F G S) (hT : TripleGraded W F G T) :
    TripleGraded W F G (S ⊓ T) :=
  ⟨h.internal.gradedSub_inf hS.graded hT.graded, h.swap.internal.gradedSub_inf hS.other hT.other⟩

lemma iInf (hU : ∀ i, TripleGraded W F G (U i)) : TripleGraded W F G (⨅ i, U i) :=
  ⟨h.internal.gradedSub_iInf (fun i => (hU i).graded),
    h.swap.internal.gradedSub_iInf (fun i => (hU i).other)⟩

end TripleGraded

lemma IsOpposed.tripleGraded_part (h : IsOpposed W F G) (P : ℤ × ℤ → Prop)
    (hp : ∀ i j : ℤ × ℤ, j.1 < i.1 → j.2 < i.2 → P i → P j) :
    TripleGraded W F G (part (delignePiece W F G) P) := by
  refine ⟨gradedSub_part .., ?_⟩
  rw [← h.swap_part_eq P hp]
  exact gradedSub_part ..

lemma IsOpposed.tripleGraded_W (h : IsOpposed W F G) (n) :
    TripleGraded W F G (W n) := by
  rw [h.W_eq_part]
  exact h.tripleGraded_part _ (by intros; omega)

/-! ### Induced filtrations -/

variable {I J : ℤ × ℤ → Submodule ℂ V} {I' J' : ℤ × ℤ → Submodule ℂ V'}

lemma BiSplits.map (h : BiSplits W F I)
    (hsurj : Surjective f) (hk : GradedSub I (LinearMap.ker f)) :
    BiSplits (fun n => (W n).map f) (fun p => (F p).map f)
      (fun i => (I i).map f) where
  internal := h.internal.map hsurj hk
  finite := h.finite.subset fun _ hi he => hi (by rw [he, Submodule.map_bot])
  eqW n := by rw [h.eqW, map_part]
  eqF p := by rw [h.eqF, map_part]

lemma BiAligned.map (h : BiAligned W I J) (f : V →ₛₗ[σ] V') :
    BiAligned (fun n => (W n).map f) (fun i => (I i).map f) (fun i => (J i).map f) := by
  intro n p q he
  rw [← Submodule.map_sup, ← Submodule.map_sup, h _ _ _ he]

lemma BiSplits.comap (h : BiSplits W' F' I')
    (hinj : Injective f) (hr : GradedSub I' (LinearMap.range f)) :
    BiSplits (fun n => (W' n).comap f) (fun p => (F' p).comap f)
      (fun i => (I' i).comap f) where
  internal := h.internal.comap hinj hr
  finite := h.finite.subset fun _ hi he => hi (by rw [he]; exact LinearMap.ker_eq_bot.mpr hinj)
  eqW n := by rw [h.eqW, h.internal.part_comap hinj hr]
  eqF p := by rw [h.eqF, h.internal.part_comap hinj hr]

lemma BiSplits.comap_sup (h : BiSplits W' F' I')
    (hinj : Injective f) (hr : GradedSub I' (LinearMap.range f)) (i n) :
    (I' i ⊔ W' n).comap f = (I' i).comap f ⊔ (W' n).comap f := by
  rw [← part_eq I' i, h.eqW, h.internal.comap_sup_part hinj hr]

lemma BiAligned.comap (h : BiAligned W' I' J')
    (hI : BiSplits W' F' I') (hJ : BiSplits W' G' J') (hinj : Injective f)
    (hrI : GradedSub I' (LinearMap.range f))
    (hrJ : GradedSub J' (LinearMap.range f)) :
    BiAligned (fun n => (W' n).comap f) (fun i => (I' i).comap f)
      (fun i => (J' i).comap f) := by
  intro n p q he
  rw [← hI.comap_sup hinj hrI, ← hJ.comap_sup hinj hrJ, h _ _ _ he]

namespace IsOpposed

section Map

variable (h : IsOpposed W F G)
include h

lemma map (hsurj : Surjective f) (hk : TripleGraded W F G (LinearMap.ker f)) :
    IsOpposed (fun n => (W n).map f) (fun p => (F p).map f) (fun q => (G q).map f) :=
  (h.biSplits.map hsurj hk.graded).opposed
    (h.swap.biSplits.map hsurj hk.other) (h.biAligned.map f)

lemma map_iff (hsurj : Surjective f) :
    IsOpposed (fun n => (W n).map f) (fun p => (F p).map f) (fun q => (G q).map f) ↔
    TripleGraded W F G (LinearMap.ker f) :=
  ⟨(TripleMap.push W F G f).ker_graded h, h.map hsurj⟩

lemma map_bijective (hf : Bijective f) :
    IsOpposed (fun n => (W n).map f) (fun p => (F p).map f) (fun q => (G q).map f) := by
  apply h.map hf.surjective
  rw [LinearMap.ker_eq_bot.mpr hf.injective]
  exact .bot ..

lemma map_piece (hsurj : Surjective f) (hk : TripleGraded W F G (LinearMap.ker f)) (i) :
    (delignePiece W F G i).map f =
      delignePiece (fun n => (W n).map f) (fun p => (F p).map f)
        (fun q => (G q).map f) i :=
  (TripleMap.push W F G f).strict_piece_surj h (h.map hsurj hk) hsurj i

lemma mkQ_iff (S : Submodule ℂ V) :
    IsOpposed (fun n => (W n).map S.mkQ) (fun p => (F p).map S.mkQ)
      (fun q => (G q).map S.mkQ) ↔
    TripleGraded W F G S := by
  rw [h.map_iff S.mkQ_surjective, Submodule.ker_mkQ]

end Map

section Comap

variable (h : IsOpposed W' F' G')
include h

lemma comap (hinj : Injective f) (hr : TripleGraded W' F' G' (LinearMap.range f)) :
    IsOpposed (fun n => (W' n).comap f) (fun p => (F' p).comap f) (fun q => (G' q).comap f) :=
  (h.biSplits.comap hinj hr.graded).opposed (h.swap.biSplits.comap hinj hr.other)
    (h.biAligned.comap h.biSplits h.swap.biSplits hinj hr.graded hr.other)

lemma comap_iff (hinj : Injective f) :
    IsOpposed (fun n => (W' n).comap f) (fun p => (F' p).comap f) (fun q => (G' q).comap f) ↔
    TripleGraded W' F' G' (LinearMap.range f) :=
  ⟨(TripleMap.pull W' F' G' f).range_graded, h.comap hinj⟩

lemma comap_bijective (hf : Bijective f) :
    IsOpposed (fun n => (W' n).comap f) (fun p => (F' p).comap f) (fun q => (G' q).comap f) := by
  apply h.comap hf.injective
  rw [LinearMap.range_eq_top.mpr hf.surjective]
  exact .top h

lemma comap_piece (hinj : Injective f) (hr : TripleGraded W' F' G' (LinearMap.range f)) (i) :
    (delignePiece W' F' G' i).comap f =
      delignePiece (fun n => (W' n).comap f) (fun p => (F' p).comap f)
        (fun q => (G' q).comap f) i :=
  (TripleMap.pull W' F' G' f).strict_piece_inj (h.comap hinj hr) h hinj i

lemma subtype_iff (S : Submodule ℂ V') :
    IsOpposed (fun n => (W' n).comap S.subtype) (fun p => (F' p).comap S.subtype)
      (fun q => (G' q).comap S.subtype) ↔
    TripleGraded W' F' G' S := by
  rw [h.comap_iff S.subtype_injective, Submodule.range_subtype]

end Comap

end IsOpposed

/-! ## Opposition by extensions -/

section Extension

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
variable {ι : U →ₗ[ℂ] V} {π : V →ₗ[ℂ] V'}
variable (he : LinearMap.range ι = LinearMap.ker π)
include he
variable {S T : Submodule ℂ V}

/-- Inclusion can be checked on ends of an exact sequence, if
we already have the opposite inclusion. -/
lemma le_of_comap_map (hts : T ≤ S)
    (h₁ : S.comap ι ≤ T.comap ι) (h₂ : S.map π ≤ T.map π) : S ≤ T := by
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_eq, ← he, sup_comm] at h₂
  rw [← inf_of_le_left h₂, ← inf_sup_assoc_of_le _ hts, inf_comm, ← Submodule.map_comap_eq]
  exact sup_le (Submodule.map_le_iff_le_comap.mpr h₁) le_rfl

/-- Compatibility of intersection with the quotient map implies
compatibility of sum with restriction. -/
lemma comap_sup_of_map_inf (hm : (S ⊓ T).map π = S.map π ⊓ T.map π) :
    (S ⊔ T).comap ι = S.comap ι ⊔ T.comap ι := by
  refine le_antisymm ?_ (sup_le (Submodule.comap_mono le_sup_left)
    (Submodule.comap_mono le_sup_right))
  intro x hx
  obtain ⟨s, hs, t, ht, hx⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hx)

  have hst : π s + π t = 0 := by
    rw [← map_add, hx, ← LinearMap.mem_ker, ← he]
    exact ⟨_,rfl⟩
  have : π s ∈ (S ⊓ T).map π := hm.ge
    ⟨⟨_,hs,rfl⟩, ⟨_, neg_mem ht, by rw [map_neg, ← eq_neg_of_add_eq_zero_left hst]⟩⟩
  obtain ⟨v,hv,hvs⟩ := this
  obtain ⟨y,hy⟩ : s - v ∈ LinearMap.range ι := by
    rw [he, LinearMap.mem_ker, map_sub, hvs, sub_self]
  refine Submodule.mem_sup.mpr ⟨y, ?_, x-y, ?_, add_sub_cancel ..⟩
  · rw [Submodule.mem_comap, hy]; exact sub_mem hs hv.1
  · rw [Submodule.mem_comap, map_sub, ← hx, hy, sub_sub_eq_add_sub,
      add_assoc, add_sub_cancel_left]
    exact add_mem ht hv.2

private lemma ext_bot {L : ℤ → Submodule ℂ V} (hl : Monotone L ∨ Antitone L)
    (h₁ : ∃ n, (L n).comap ι = ⊥) (h₂ : ∃ n, (L n).map π = ⊥) : ∃ n, L n = ⊥ := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨n,hn₁,hn₂⟩ : ∃ n, L n ≤ L a ∧ L n ≤ L b :=
    hl.elim (fun h => ⟨min a b, h (min_le_left ..), h (min_le_right ..)⟩)
      (fun h => ⟨max a b, h (le_max_left ..), h (le_max_right ..)⟩)
  exact ⟨n, bot_unique (le_of_comap_map he bot_le
    ((Submodule.comap_mono hn₁).trans (ha.le.trans bot_le))
    ((Submodule.map_mono hn₂).trans (hb.le.trans bot_le)))⟩

private lemma ext_top {L : ℤ → Submodule ℂ V} (hl : Monotone L ∨ Antitone L)
    (h₁ : ∃ n, (L n).comap ι = ⊤) (h₂ : ∃ n, (L n).map π = ⊤) : ∃ n, L n = ⊤ := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨n,hn₁,hn₂⟩ : ∃ n, L a ≤ L n ∧ L b ≤ L n :=
    hl.elim (fun h => ⟨max a b, h (le_max_left ..), h (le_max_right ..)⟩)
      (fun h => ⟨min a b, h (min_le_left ..), h (min_le_right ..)⟩)
  exact ⟨n, top_unique (le_of_comap_map he le_top
    (le_top.trans (ha.ge.trans (Submodule.comap_mono hn₁)))
    (le_top.trans (hb.ge.trans (Submodule.map_mono hn₂))))⟩

variable (hW : Monotone W)
include hW

private lemma comap_slice (hπ : ∀ n p, (W n ⊓ F p).map π = (W n).map π ⊓ (F p).map π)
    (n p : ℤ) :
    (W (n-1) ⊔ (W n ⊓ F p)).comap ι =
      (W (n-1)).comap ι ⊔ ((W n).comap ι ⊓ (F p).comap ι) := by
  rw [← Submodule.comap_inf]
  apply comap_sup_of_map_inf he
  have h := hW (show n-1 ≤ n by omega)
  rw [← inf_assoc, inf_of_le_left h, hπ, hπ, ← inf_assoc,
    inf_of_le_left (Submodule.map_mono h)]

variable (hF : Antitone F) (hG : Antitone G)
variable (h₁ : IsOpposed (fun n => (W n).comap ι) (fun p => (F p).comap ι) (fun q => (G q).comap ι))
variable (h₂ : IsOpposed (fun n => (W n).map π) (fun p => (F p).map π) (fun q => (G q).map π))
include hF hG h₁ h₂

/-- Extension criterion. In an exact sequence, if the induced filtrations
on both ends are opposed, and intersection of W with F and with G commutes
with taking the quotient, the middle term is opposed. -/
lemma isOpposed_extension
    (hWF : ∀ n p, (W n ⊓ F p).map π = (W n).map π ⊓ (F p).map π)
    (hWG : ∀ n q, (W n ⊓ G q).map π = (W n).map π ⊓ (G q).map π) :
    IsOpposed W F G where
  monoW := hW
  antiF := hF
  antiG := hG
  botW := ext_bot he (.inl hW) h₁.botW h₂.botW
  topW := ext_top he (.inl hW) h₁.topW h₂.topW
  botF := ext_bot he (.inr hF) h₁.botF h₂.botF
  topF := ext_top he (.inr hF) h₁.topF h₂.topF
  botG := ext_bot he (.inr hG) h₁.botG h₂.botG
  topG := ext_top he (.inr hG) h₁.topG h₂.topG
  disjoint n p q hpq := by
    apply le_of_comap_map he (le_inf le_sup_left le_sup_left)
    · rw [Submodule.comap_inf, comap_slice he hW hWF, comap_slice he hW hWG]
      exact h₁.disjoint _ _ _ hpq
    · apply (Submodule.map_inf_le π).trans
      rw [Submodule.map_sup, Submodule.map_sup, hWF, hWG]
      exact h₂.disjoint _ _ _ hpq
  spanning n p q hpq := by
    apply le_of_comap_map he (sup_le (sup_le (hW (by omega)) inf_le_left) inf_le_left)
    · apply (h₁.spanning _ _ _ hpq).trans
      rw [← comap_slice he hW hWF, ← Submodule.comap_inf]
      exact sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right)
    · rw [Submodule.map_sup, Submodule.map_sup, hWF, hWG]
      exact h₂.spanning _ _ _ hpq

/-- In particular, suffices for exact sequences given by cutting W,
where all subobject weights are ≤ all quotient weights.
Here the hypothesis is written as comparability. -/
lemma isOpposed_extension_cut
    (hcut : ∀ n, LinearMap.ker π ≤ W n ∨ W n ≤ LinearMap.ker π) :
    IsOpposed W F G := by
  have hw (n : ℤ) (S : Submodule ℂ V) :
      (W n ⊓ S).map π = (W n).map π ⊓ S.map π := by
    rcases hcut n with h|h
    · rw [inf_comm, inf_comm ((W n).map π), Submodule.map_inf_eq_map_inf_comap,
        Submodule.comap_map_eq, sup_eq_left.mpr h]
    · exact le_antisymm (Submodule.map_inf_le π)
        (inf_le_left.trans ((Submodule.map_le_iff_le_comap.mpr h :
          (W n).map π ≤ ⊥).trans bot_le))
  exact isOpposed_extension he hW hF hG h₁ h₂ (fun n _ => hw n _) (fun n _ => hw n _)

end Extension

/-! ### Products -/

private lemma prod_bot {ι : Type*} [LinearOrder ι]
    {L : ι → Submodule ℂ V} {L' : ι → Submodule ℂ V'}
    (hl : Monotone L) (hl' : Monotone L') (h : ∃ n, L n = ⊥) (h' : ∃ n, L' n = ⊥) :
    ∃ n, (L n).prod (L' n) = ⊥ := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨min a b, bot_unique
    ((Submodule.prod_mono (hl (min_le_left ..)) (hl' (min_le_right ..))).trans ?_)⟩
  rw [ha, hb, Submodule.prod_bot]

private lemma prod_top {ι : Type*} [LinearOrder ι]
    {L : ι → Submodule ℂ V} {L' : ι → Submodule ℂ V'}
    (hl : Monotone L) (hl' : Monotone L') (h : ∃ n, L n = ⊤) (h' : ∃ n, L' n = ⊤) :
    ∃ n, (L n).prod (L' n) = ⊤ := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨max a b, top_unique
    (le_trans ?_ (Submodule.prod_mono (hl (le_max_left ..)) (hl' (le_max_right ..))))⟩
  rw [ha, hb, Submodule.prod_top]

lemma IsOpposed.prod (h : IsOpposed W F G) (h' : IsOpposed W' F' G') :
    IsOpposed (fun n => (W n).prod (W' n))
      (fun p => (F p).prod (F' p)) (fun q => (G q).prod (G' q)) where
  monoW := fun _ _ hn => Submodule.prod_mono (h.monoW hn) (h'.monoW hn)
  antiF := fun _ _ hp => Submodule.prod_mono (h.antiF hp) (h'.antiF hp)
  antiG := fun _ _ hq => Submodule.prod_mono (h.antiG hq) (h'.antiG hq)
  botW := prod_bot h.monoW h'.monoW h.botW h'.botW
  topW := prod_top h.monoW h'.monoW h.topW h'.topW
  botF := prod_bot (ι := ℤᵒᵈ) h.antiF.dual_left h'.antiF.dual_left h.botF h'.botF
  topF := prod_top (ι := ℤᵒᵈ) h.antiF.dual_left h'.antiF.dual_left h.topF h'.topF
  botG := prod_bot (ι := ℤᵒᵈ) h.antiG.dual_left h'.antiG.dual_left h.botG h'.botG
  topG := prod_top (ι := ℤᵒᵈ) h.antiG.dual_left h'.antiG.dual_left h.topG h'.topG
  disjoint n p q hpq := by
    simp only [Submodule.prod_inf_prod, Submodule.prod_sup_prod]
    exact Submodule.prod_mono (h.disjoint _ _ _ hpq) (h'.disjoint _ _ _ hpq)
  spanning n p q hpq := by
    simp only [Submodule.prod_inf_prod, Submodule.prod_sup_prod]
    exact Submodule.prod_mono (h.spanning _ _ _ hpq) (h'.spanning _ _ _ hpq)

private lemma iSup_prod {ι : Sort*} (s : ι → Submodule ℂ V) (t : ι → Submodule ℂ V') :
    ⨆ i, (s i).prod (t i) = (⨆ i, s i).prod (⨆ i, t i) := by
  simp only [LinearMap.prod_eq_sup_map, Submodule.map_iSup, iSup_sup_eq]

variable (W F G W' F' G')

lemma delignePiece_prod (i) :
    delignePiece (fun n => (W n).prod (W' n)) (fun p => (F p).prod (F' p))
      (fun q => (G q).prod (G' q)) i =
      (delignePiece W F G i).prod (delignePiece W' F' G' i) := by
  simp only [delignePiece, deligneTail, Submodule.prod_inf_prod,
    iSup_prod, Submodule.prod_sup_prod]

lemma deligneColumn_prod (p) :
    deligneColumn (fun n => (W n).prod (W' n)) (fun p => (F p).prod (F' p))
      (fun q => (G q).prod (G' q)) p =
      (deligneColumn W F G p).prod (deligneColumn W' F' G' p) := by
  simp only [deligneColumn, delignePiece_prod, iSup_prod]

/-! ### Order isomorphisms -/

variable {W F G W' F' G'}
variable (e : Submodule ℂ V ≃o Submodule ℂ V')

lemma IsOpposed.orderIso (h : IsOpposed W F G) :
    IsOpposed (fun n => e (W n)) (fun p => e (F p)) (fun q => e (G q)) where
  monoW := e.monotone.comp h.monoW
  antiF := e.monotone.comp_antitone h.antiF
  antiG := e.monotone.comp_antitone h.antiG
  botW := h.botW.imp fun _ he => by rw [he, map_bot]
  topW := h.topW.imp fun _ he => by rw [he, map_top]
  botF := h.botF.imp fun _ he => by rw [he, map_bot]
  topF := h.topF.imp fun _ he => by rw [he, map_top]
  botG := h.botG.imp fun _ he => by rw [he, map_bot]
  topG := h.topG.imp fun _ he => by rw [he, map_top]
  disjoint n p q hpq := by
    simp only [← map_inf, ← map_sup]
    exact e.monotone (h.disjoint _ _ _ hpq)
  spanning n p q hpq := by
    simp only [← map_inf, ← map_sup]
    exact e.monotone (h.spanning _ _ _ hpq)

lemma isOpposed_orderIso_iff :
    IsOpposed (fun n => e (W n)) (fun p => e (F p)) (fun q => e (G q)) ↔
      IsOpposed W F G :=
  ⟨fun h => by simpa only [OrderIso.symm_apply_apply] using h.orderIso e.symm,
    fun h => h.orderIso e⟩

lemma orderIso_delignePiece (W F G : ℤ → Submodule ℂ V) (i) :
    e (delignePiece W F G i) =
      delignePiece (fun n => e (W n)) (fun p => e (F p)) (fun q => e (G q)) i := by
  simp only [delignePiece, deligneTail, map_inf, map_sup, map_iSup]

lemma orderIso_deligneColumn (W F G : ℤ → Submodule ℂ V) (p) :
    e (deligneColumn W F G p) =
      deligneColumn (fun n => e (W n)) (fun p => e (F p)) (fun q => e (G q)) p := by
  simp only [deligneColumn, map_iSup, orderIso_delignePiece]

lemma gradedSub_orderIso {ι : Type*} {L : ι → Submodule ℂ V} {S}
    (h : GradedSub L S) : GradedSub (fun i => e (L i)) (e S) := by
  simpa only [GradedSub, map_iSup, map_inf] using e.monotone h

lemma TripleGraded.orderIso {S} (h : TripleGraded W F G S) :
    TripleGraded (fun n => e (W n)) (fun p => e (F p)) (fun q => e (G q)) (e S) := by
  constructor
  · simpa only [orderIso_delignePiece] using gradedSub_orderIso e h.graded
  · simpa only [orderIso_delignePiece] using gradedSub_orderIso e h.other

end OAI.NumberTheory.Transcendence.Groups
