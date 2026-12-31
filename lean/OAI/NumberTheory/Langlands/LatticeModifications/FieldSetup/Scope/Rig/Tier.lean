module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Bass
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow

/-!
# Marking tiers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tags.String MGL Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} {z : S.Timbre p}
    {u : a.U z} {d : AutoSpace S.n F} {x y : a.String z}
    {k : ℕ} {C s t : ℝ}

variable (l) in
def Via (d e : AutoSpace S.n F) : Prop :=
  ∃ j : l.J, e = mark d j

variable {e e' : AutoSpace S.n F} [HaveLocale]

@[simp] lemma mark_one (d : AutoSpace S.n F) : mark d (1 : l.J) = d := view_one d

lemma mark_mul (d : AutoSpace S.n F) (j i : l.J) : mark d (j*i) = mark (mark d j) i := by
  unfold mark
  rw [← view_mul,Prod.mk_mul_mk,Prod.mk_mul_mk,one_mul,one_mul]

lemma continuous_mark (l : S.Scope p) :
    Continuous (Function.uncurry (mark (l := l))) := by
  let := l.action
  let f : AutoSpace S.n F × l.J → AutoSpace S.n F × l.Window :=
    fun z => (z.1,1,z.2,1)
  have hf : Continuous f := by unfold f; fun_prop
  have h : Continuous (Function.uncurry l.view) := l.geometry_OK.continuous
  have e : Function.uncurry (mark (l := l)) = Function.uncurry l.view ∘ f := by
    funext z; simp only [Function.uncurry,Function.comp_apply,f,mark]
  rw [e]
  exact h.comp hf

@[refl] lemma Via.refl (l : S.Scope p) (d) : Via l d d := ⟨1,(mark_one _).symm⟩

@[symm] lemma Via.symm (h : Via l d e) : Via l e d := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨j⁻¹,by rw [← mark_mul,mul_inv_cancel,mark_one]⟩

@[trans] lemma Via.trans (h : Via l d e) (h' : Via l e e') : Via l d e' := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨i,rfl⟩ := h'
  exact ⟨_,(mark_mul ..).symm⟩

lemma Via.move (h : Via l d e) (j : l.J) : Via l d (mark e j) :=
  h.trans ⟨_,rfl⟩

lemma compact_mark {D : Set (AutoSpace S.n F)} (hD : IsCompact D)
    {K : Set l.J} (hK : IsCompact K) :
    IsCompact (image2 mark D K) := by
  have e : image2 mark D K = Function.uncurry mark '' (D ×ˢ K) :=
    Set.ext fun _ => ⟨fun ⟨x,hx,y,hy,h⟩ => ⟨(x,y),⟨hx,hy⟩,h⟩,
      fun ⟨_,⟨hx,hy⟩,h⟩ => ⟨_,hx,_,hy,h⟩⟩
  rw [e]
  exact (hD.prod hK).image (continuous_mark l)

lemma tier_mark (k : ℕ) {K : Set l.J} (hK : IsCompact K) :
    ∃ n, ∀ d ∈ levels S k, ∀ j ∈ K, mark d j ∈ levels S n := by
  obtain ⟨n,h⟩ := (levels S).exists_superset_of_isCompact
    (compact_mark ((levels S).isCompact k) hK)
  exact ⟨n,fun _ hd _ hj => h (mem_image2_of_mem hd hj)⟩

lemma tier_shift (l : S.Scope p) (k : ℕ) {K : Set l.J} (hK : IsCompact K) :
    ∃ n : ℕ, ∀ j ∈ K, ∀ {q : l.Quake} {s : Bool} {x : q.String s},
      x.Bounded k → (q.shift j x).Bounded n := by
  obtain ⟨b,h⟩ := l.bounded_compact hK
  exact ⟨k+b,fun j hj _ _ _ hx => by
    rw [Nat.cast_add]
    exact l.shift_bounded (h j hj) hx⟩
