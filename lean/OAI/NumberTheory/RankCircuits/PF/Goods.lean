module

public import OAI.NumberTheory.RankCircuits.PF.Rules
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

/-!
# Nonzero tensors modulo local reindexing

Using supplied Bursa object monoid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

def goods (S K : Type) [Field K] : Submonoid (Obj K S) where
  carrier := {o | o ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

abbrev Goods (S K : Type) [Field K] := (goods S K : Type _)

def pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) : Goods S K :=
  ⟨(Raw.of L T).obj, Raw.obj_ne.mpr h⟩

lemma pack_mul [Finite X] [Finite Y] (L : Layout S X) (N : Layout S Y)
    {T : X → K} {U : Y → K} (h : T ≠ 0) (k : U ≠ 0) :
    pack L h * pack N k = pack (L.prod N) (tmul_ne_zero h k) := rfl

lemma pack_pow [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (n : ℕ) :
    pack L h ^ n = pack (L.pow n) (tpow_ne_zero h n) := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact (Raw.power_obj (Raw.of L T) n).symm


lemma presentation (g : Goods S K) :
    ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
      g = pack L h := by
  obtain ⟨r,hr⟩ := Obj.exists_rep g.val
  have : r.obj ≠ 0 := hr.symm ▸ (show g.val ≠ 0 from g.property)
  exact ⟨_, Fintype.ofFinite _, r.lay, r.val, Raw.obj_ne.mp this, Subtype.ext hr.symm⟩

section Descend
variable (f : {X : Type} → [Fintype X] → Layout S X → (X → K) → ℝ)

/-- Value on any presentation, if invariant. -/
def descend (g : Goods S K) : ℝ :=
  sInf {v | ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
    g = pack L h ∧ v = f L T}

lemma descend_pack
    (hf : ∀ {X Y} [Fintype X] [Fintype Y] {L : Layout S X} {N : Layout S Y}
      {T U}, T ≠ 0 → U ≠ 0 → ∀ e : X ≃ Y, L.Local N e →
      (∀ x, T x = U (e x)) → f N U ≤ f L T)
    [Fintype X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    descend f (pack L ht) = f L T := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_,_,L,T,ht,rfl,rfl⟩, ?_⟩
  rintro _ ⟨Y,_,N,U,hu,eq,rfl⟩

  have hr : (Raw.of N U).obj = (Raw.of L T).obj := congrArg Subtype.val eq.symm
  obtain ⟨e,he,h⟩ := Raw.iso_of hr (Raw.obj_ne.mpr hu)
  exact hf hu ht e he h

end Descend

def size : Goods S K → ℝ := descend (fun {X} _ _ _ => fmt X)

lemma size_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    size (pack L ht) = fmt X := by
  let := Fintype.ofFinite X
  unfold size
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U _ _ e _ _
  unfold fmt
  rw [Nat.card_congr e]

lemma size_nonneg (a : Goods S K) : 0 ≤ size a := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  rw [size_pack]
  exact fmt_nonneg X

lemma size_mul (a b : Goods S K) : size (a*b) = size a + size b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  have := nonempty_tensor ht
  have := nonempty_tensor hu
  rw [pack_mul,size_pack,size_pack,size_pack]
  simp only [fmt, Fintype.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity)]


/-- Relabel sites. -/
def name {S'} (f : S → S') : Goods S K →* Goods S' K :=
  ((Obj.map f).toMonoidHom.comp (goods _ _).subtype).codRestrict (goods _ _)
    (fun g => mt (Obj.map_eq_zero f _).mp g.property)

lemma name_pack {S'} (f : S → S') [Finite X] (L : Layout S X)
    {T : X → K} (ht : T ≠ 0) : name f (pack L ht) = pack (L.map f) ht := rfl

namespace Session

variable (s : Session P K)

def high : Goods S K → ℝ := descend (fun _ T => s.ht T)

lemma ht_le [Finite X] {T : X → K} (ht : T ≠ 0)
    {b : ℝ} (h : ∀ x, s.v (T x) ≤ exp b) :
    s.ht T ≤ b := by
  obtain ⟨x,_,e⟩ := (s.ht_spec ht).2
  exact Real.exp_le_exp.mp (e ▸ h x)

lemma high_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    s.high (pack L ht) = s.ht T := by
  let := Fintype.ofFinite X
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U ht hu e _ h
  refine s.ht_le hu ?_
  rintro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← h]
  exact (s.ht_spec ht).1 x


lemma high_mul (a b : Goods S K) : s.high (a*b) = s.high a + s.high b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul,high_pack,high_pack,high_pack]
  obtain ⟨h1,x,_,hx⟩ := s.ht_spec ht
  obtain ⟨h2,y,_,hy⟩ := s.ht_spec hu
  apply le_antisymm
  · refine s.ht_le (tmul_ne_zero ht hu) (fun a => ?_)
    rw [tmul_apply,map_mul,Real.exp_add]
    exact mul_le_mul (h1 _) (h2 _) (s.v.nonneg _) (Real.exp_pos _).le
  · have h := (s.ht_spec (tmul_ne_zero ht hu)).1 (x,y)
    rwa [tmul_apply,map_mul,hx,hy,← Real.exp_add,Real.exp_le_exp] at h

def raw : Goods S K → ℝ := descend (fun L T => s.q L T)

variable [Fintype V] [Nonempty V]

lemma raw_pack [Fintype X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    s.raw (pack L ht) = s.q L T := by
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U ht hu e he h
  exact s.q_iso_le hu ht e he (fun x => (h x).symm)


lemma raw_inc (a b : Goods S K) :
    s.k * s.high b ≤ s.raw (a*b) - s.raw a ∧
    s.raw (a*b) - s.raw a ≤ s.k * s.high b + P.spread * size b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul, raw_pack, raw_pack, high_pack, size_pack]
  constructor
  · cash [s.q_inc_lower L N ht hu]
  · cash [s.q_inc_upper L N ht hu]

end Session
end OAI.NumberTheory.RankCircuits.PF
