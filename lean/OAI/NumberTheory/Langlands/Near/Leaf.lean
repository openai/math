module

public import OAI.NumberTheory.Langlands.Near.Samples

/-!
# Leaves

Cut a sample system along a "connected component" through the basepoint. An idempotent can isolate the leaf to arbitrary
finite precision in the deck group. Its trace gives a nonzero constant,
used in showing that restriction has no new scalars.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

variable {X K : Type} [NormedField K]

/-- A 0-1 valued function. -/
def Flag (f : Row X K) : Prop := ∀ x, f x = 0 ∨ f x = 1

lemma Flag.flip {f : Row X K} (hf : Flag f) : Flag (1 - f) := by
  intro x
  rcases hf x with e|e <;> simp [e]

lemma Flag.mul {f g : Row X K} (hf : Flag f) (hg : Flag g) : Flag (f * g) := by
  intro x
  rcases hf x with e|e <;> rcases hg x with d|d <;> simp [e,d]

/-- Every flag is constant. -/
def Single (A : Scalars X K) : Prop :=
  ∀ ⦃f⦄, f ∈ A → Flag f → ∀ x y, f x = f y

lemma Single.finite {A : Scalars X K} (s : Single A) {f} (hf : f ∈ A) (T : Finset K)
    (hT : ∀ x, f x ∈ T) (x y : X) : f x = f y := by
  classical
  let D := T.erase (f x)
  let q (t : K) := (f x - t)⁻¹ • (f - algebraMap K (Row X K) t)
  let g := ∏ t ∈ D, q t
  have hg : g ∈ A :=
    A.prod_mem fun _ _ => A.smul_mem (A.sub_mem hf (A.algebraMap_mem _)) _
  have val (z : X) : g z = if f z = f x then 1 else 0 := by
    simp only [g,Row.prod_apply]
    split_ifs with e
    · refine Finset.prod_eq_one fun t ht => ?_
      simp [q,e,sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm]
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,hT z⟩) (by simp [q])
  have e := s hg (fun z => by rw [val]; split <;> simp) x y
  by_contra h
  simp [val,Ne.symm h] at e

lemma single_domain (A : Scalars X K) [NoZeroDivisors A] : Single A := by
  intro f hf h x y
  let a : A := ⟨f,hf⟩
  have : a * (1 - a) = 0 := by
    apply Subtype.ext
    change f * (1 - f) = 0
    ext t
    rcases h t with e|e <;> simp [e]
  rcases mul_eq_zero.mp this with e|e
  · have : f = 0 := congrArg Subtype.val e
    simp [this]
  · have : f = 1 := congrArg Subtype.val (sub_eq_zero.mp e).symm
    simp [this]

namespace Samples

variable {R : Scalars X K} {H : Type} [Group H] [TopologicalSpace H]
variable (S : Samples R H)

/-- On the same leaf. -/
def Same (a b : X × H) : Prop :=
  ∀ ⦃f⦄, f ∈ S.A → Flag f → f a = f b

namespace Same

variable {S} {a b c : X × H}

lemma refl : S.Same a a := fun _ _ _ => rfl

lemma symm (h : S.Same a b) : S.Same b a := fun _ hf e => (h hf e).symm

lemma trans (h : S.Same a b) (k : S.Same b c) : S.Same a c :=
  fun _ hf e => (h hf e).trans (k hf e)

lemma right {x y : X} {j k : H} (h : S.Same (x,j) (y,k)) (l : H) :
    S.Same (x,j*l) (y,k*l) := fun _ hf e => h (S.move l hf) (fun _ => e _)

end Same

/-- Stabilizer of the leaf through (o,1). -/
def stabilizer (o : X) : Subgroup H where
  carrier := {k | S.Same (o,k) (o,1)}
  one_mem' := .refl
  mul_mem' {j k} hj hk := by
    have e := Same.right hj k
    rw [one_mul] at e
    exact e.trans hk
  inv_mem' {j} hj := by
    have e := Same.right hj j⁻¹
    rw [mul_inv_cancel,one_mul] at e
    exact e.symm

lemma not_same {a b : X × H} (h : ¬ S.Same a b) :
    ∃ f ∈ S.A, Flag f ∧ f a = 0 ∧ f b = 1 := by
  unfold Same at h
  push Not at h
  obtain ⟨f,hf,e,ne⟩ := h
  rcases e a with ha|ha
  · exact ⟨f,hf,e,ha,(e b).resolve_left (fun hb => ne (ha.trans hb.symm))⟩
  · have hb := (e b).resolve_right (fun hb => ne (ha.trans hb.symm))
    exact ⟨_, S.A.sub_mem S.A.one_mem hf, e.flip, by simp [ha], by simp [hb]⟩

section

variable [IsTopologicalGroup H]

lemma closed_stabilizer (o : X) : IsClosed (S.stabilizer o : Set H) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro k hk
  obtain ⟨f,hf,e,z,w⟩ := S.not_same hk
  obtain ⟨_,u⟩ := S.smooth hf
  refine ⟨_, ?_, u.open_fiber o {0}, z⟩
  rintro l (hl : f (o,l) = 0) (h : S.Same _ _)
  exact zero_ne_one (hl.symm.trans ((h hf e).trans w))

lemma cutFlag (x : X) (b : X × H) {D : Set H} (hD : IsCompact D)
    (h : ∀ k ∈ D, ¬ S.Same (x,k) b) :
    ∃ f ∈ S.A, (Flag f ∧ f b = 1) ∧ ∀ k ∈ D, f (x,k) = 0 := by
  apply S.cut (fun f => Flag f ∧ f b = 1) x hD
  · exact ⟨fun _ => Or.inr rfl,rfl⟩
  · exact fun _ _ hf hg => ⟨hf.1.mul hg.1, by simp [hf.2,hg.2]⟩
  · intro k hk
    obtain ⟨f,hf,e,z,w⟩ := S.not_same (h k hk)
    exact ⟨f,hf,⟨e,w⟩,z⟩

variable [CompactSpace H]

instance (o : X) : CompactSpace (S.stabilizer o) :=
  isCompact_iff_compactSpace.mp (S.closed_stabilizer o).isCompact

variable [CharZero K]

lemma traceFlag (s : Single R) {U : Levels H} {f} (hf : f ∈ S.A)
    (e : Flag f) (hu : Level U f) {o : X} (ho : f (o,1) = 1) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, sumAt (rep U) f x = c := by
  classical
  let D (x : X) := Finset.univ.filter (fun i => f (x,rep U i) = 1)
  have count (x : X) : sumAt (rep U) f x = (D x).card := by
    simp only [D,sumAt_apply]
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases e (x,rep U i) with h|h <;> simp [h]
  refine ⟨sumAt (rep U) f o, ?_, ?_⟩
  · rw [count]
    have h : (D o).Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu.point o (by simp)).trans ho⟩⟩
    exact_mod_cast h.card_pos.ne'
  · intro x
    refine s.finite (S.trace_rep hf hu)
      (Finset.univ.image (fun T : Finset (Cell U) => (T.card : K))) ?_ x o
    intro y
    exact Finset.mem_image.mpr ⟨D y,Finset.mem_univ _,(count y).symm⟩

lemma hits (s : Single R) (o x : X) : ∃ k, S.Same (x,k) (o,1) := by
  by_contra! h
  obtain ⟨f,hf,⟨e,w⟩,z⟩ := S.cutFlag x (o,1) isCompact_univ (fun k _ => h k)
  obtain ⟨_,u⟩ := S.smooth hf
  obtain ⟨c,hc,t⟩ := S.traceFlag s hf e u w
  exact hc (by rw [← t x,sumAt_apply]; exact Finset.sum_eq_zero fun _ _ => z _ trivial)

end

/-- Choice of points on the leaf. -/
structure Section (o : X) where
  atX : X → H
  origin : atX o = 1
  same (x : X) : S.Same (x, atX x) (o,1)

lemma has_section [IsTopologicalGroup H] [CompactSpace H] [CharZero K]
    (s : Single R) (o : X) : Nonempty (S.Section o) := by
  classical
  choose k hk using S.hits s o
  refine ⟨fun x => if x = o then 1 else k x, by simp, ?_⟩
  intro x
  split
  · subst x
    exact .refl
  · exact hk x

namespace Section

variable {S} {o : X} (p : S.Section o)

lemma shift (x : X) (k : H) :
    S.Same (x,p.atX x * k) (o,k) := by
  simpa using (p.same x).right k

lemma mem (x : X) (h : H) :
    (p.atX x)⁻¹ * h ∈ S.stabilizer o ↔ S.Same (x,h) (o,1) := by
  have e := p.shift x ((p.atX x)⁻¹ * h)
  rw [mul_inv_cancel_left] at e
  exact ⟨fun h => e.trans h, fun h => e.symm.trans h⟩

def embed (t : X × S.stabilizer o) : X × H :=
  (t.1, p.atX t.1 * t.2)

lemma same_embed (t : X × S.stabilizer o) : S.Same (p.embed t) (o,1) :=
  (p.shift t.1 t.2).trans t.2.property

def restrict : Column X H K →ₐ[K] Column X (S.stabilizer o) K :=
  Row.pull p.embed

lemma deck_restrict (k : S.stabilizer o) (f : Column X H K) :
    deck k (p.restrict f) = p.restrict (deck (k : H) f) := by
  ext ⟨x,l⟩
  simp [restrict,embed,mul_assoc]

variable [IsTopologicalGroup H] [CompactSpace H]

/-- For any sample, we can isolate the leaf well enough that at every
selected point the value of the sample occurs on that leaf over the
same x. Only need to isolate over o in view of transport by p. -/
lemma pick {f} (hf : f ∈ S.A) :
    ∃ e ∈ S.A, Flag e ∧ e (o,1) = 1 ∧
      ∀ x h, e (x,h) ≠ 0 → ∃ k, p.restrict f (x,k) = f (x,h) := by
  obtain ⟨U,u⟩ := S.smooth hf
  let T := code U '' (S.stabilizer o : Set H)
  let D := code U ⁻¹' Tᶜ
  have hc : IsCompact D :=
    ((isClosed_discrete _).preimage (continuous_code U)).isCompact
  obtain ⟨e,he,⟨g,w⟩,z⟩ := S.cutFlag o (o,1) hc (fun k no a => no ⟨k,a,rfl⟩)
  refine ⟨e,he,g,w, fun x h ne => ?_⟩
  let d := (p.atX x)⁻¹ * h
  have hd : p.atX x * d = h := mul_inv_cancel_left ..
  have ct : code U d ∈ T := by
    by_contra nt
    exact ne (by rw [← hd]; exact (p.shift x d he g).trans (z d nt))
  obtain ⟨k,hk,ek⟩ := ct
  refine ⟨⟨k,hk⟩, ?_⟩
  change f (x,p.atX x * k) = _
  exact u.point x (by rw [map_mul,ek,← map_mul,hd])

lemma single : Single (S.A.map p.restrict) := by
  rintro _ ⟨f,hf,rfl⟩ g
  obtain ⟨e,he,w,c,h⟩ := p.pick hf
  have flag : Flag (e*f) := by
    rintro ⟨x,k⟩
    rcases w (x,k) with z|z
    · simp [z]
    · obtain ⟨l,el⟩ := h x k (z.symm ▸ one_ne_zero)
      simpa [z, ← el] using g (x,l)
  have val (t) : p.restrict f t = f (o,1) := by
    have a := p.same_embed t he w
    have b := p.same_embed t (S.A.mul_mem he hf) flag
    simpa [a,c, restrict] using b
  exact fun x y => (val x).trans (val y).symm

variable [CharZero K]

lemma scalar (s : Single R) {a} (ha : base a ∈ S.A.map p.restrict) : a ∈ R := by
  obtain ⟨f,hf,ef⟩ := ha
  change p.restrict f = base a at ef
  obtain ⟨e,he,w,z,h⟩ := p.pick hf
  have hprod : base a * e ∈ S.A := by
    have : base a * e = f * e := by
      ext ⟨x,k⟩
      by_cases b : e (x,k) = 0
      · simp [b]
      obtain ⟨l,el⟩ := h x k b
      simp [← el,ef]
    rw [this]
    exact S.A.mul_mem hf he
  obtain ⟨U,u⟩ := S.smooth he
  obtain ⟨c,ne,hc⟩ := S.traceFlag s he w u z
  have t := R.smul_mem (S.trace_rep hprod ((level_base U _).mul u)) c⁻¹
  have : c⁻¹ • sumAt (rep U) (base a * e) = a := by
    rw [sumAt_mul]
    ext
    simp [hc,mul_comm _ c,ne]
  rwa [this] at t

/-- Restrict samples to the leaf using our choice of section. -/
def leaf (s : Single R) : Samples R (S.stabilizer o) where
  A := S.A.map p.restrict
  scalar := p.scalar s
  lift h := ⟨_, S.lift h, rfl⟩
  sep x {k l} ne := by
    have n : p.atX x * (k : H) ≠ p.atX x * (l : H) :=
      fun e => ne (Subtype.ext (mul_left_cancel e))
    obtain ⟨f,hf,e⟩ := S.sep x n
    exact ⟨_,⟨_,hf,rfl⟩,e⟩
  move := by
    rintro k _ ⟨f,hf,rfl⟩
    exact ⟨_, S.move _ hf, (p.deck_restrict k f).symm⟩
  smooth := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨U,u⟩ := S.smooth hf
    let V : Levels (S.stabilizer o) :=
      ⟨⟨U.toSubgroup.comap (S.stabilizer o).subtype,
        U.isOpen.preimage continuous_subtype_val⟩, U.isNormal'.comap _⟩
    refine ⟨V, fun k hk => ?_⟩
    change deck k (p.restrict f) = p.restrict f
    rw [deck_restrict, u (k : H) hk]

end Section
end Samples
