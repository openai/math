module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Circle

/-! The daylight rates are ordered pointwise. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Daylight

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

instance : Nonempty (Daylight S) :=
  ⟨⟨fun _ _ _ _ => 1, fun _ _ _ _ => one_pos⟩⟩

instance : SemilatticeInf (Daylight S) where
  le D E := ∀ {p : Nat.Primes} (l : S.Scope p) {a} (x : l.RootDay a) (s : Set S.clock.Color),
    D.rate l x s ≤ E.rate l x s
  le_refl _ _ _ _ _ _ := le_rfl
  le_trans _ _ _ h k _ l _ x s := (h l x s).trans (k l x s)
  le_antisymm := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h k
    congr
    funext p l a x s
    exact le_antisymm (h l x s) (k l x s)
  inf D E := ⟨fun l _ x s => min (D.rate l x s) (E.rate l x s),
    fun l _ x s => lt_min (D.pos l x s) (E.pos l x s)⟩
  inf_le_left _ _ _ _ _ _ _ := min_le_left _ _
  inf_le_right _ _ _ _ _ _ _ := min_le_right _ _
  le_inf _ _ _ h k _ l _ x s := le_min (h l x s) (k l x s)

variable {D E : Daylight S} {p : Nat.Primes} {a : S.QuakeShape}

lemma rate_le (h : D ≤ E) (l : S.Scope p) (x : l.RootDay a) (s) :
    D.rate l x s ≤ E.rate l x s :=
  h l x s

lemma aperture_le (h : D ≤ E) {l : S.Scope p} (x : l.RootDay a) (s)
    {R : ℝ} (hR : 0 ≤ R) (A : Badges) :
    D.aperture x s R A ≤ E.aperture x s R A :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rate_le h l x s) hR)
    (Finset.sum_nonneg fun b _ => by exact_mod_cast b.pos.le)

lemma Lets.of_le {I : Type} {l : S.Scope p} {y : ℕ → S.QuakeShape} {j}
    {v : I → Venue l y} {U s A} {f : Fleck v j} {u}
    (t : D.Lets U s A f u) (h : D ≤ E) :
    E.Lets U s A f u := by
  obtain ⟨x,K,R,c,k,r,p,b,e⟩ := t
  exact ⟨_,_,_,c,k,r,p,b,e.trans (aperture_le h x K p.le A)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Daylight
