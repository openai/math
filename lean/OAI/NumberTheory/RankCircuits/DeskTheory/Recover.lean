module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Push

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config

variable {S : Scene} {K Ω Ω' α β : Type} [Field K]
variable {x y z : Config S K Ω} {p : S.Site} {f : Ω → α}

/-- Appending records by chords. -/
inductive Amend : Config S K Ω → Config S K Ω → Prop where
  | chord {x : Config S K Ω} {p q m : S.Site} {A : Type} {g : Ω → A} {t : ℝ}
      (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
      (hp : x.Holds p g) (hq : x.Holds q g) :
      Amend x (x + record m g)
  | refl (x : Config S K Ω) : Amend x x
  | trans {x y z : Config S K Ω} : Amend x y → Amend y z → Amend x z

namespace Amend

lemma add_right (h : Amend x y) (z : Config S K Ω) : Amend (x+z) (y+z) := by
  induction h with
  | chord ht hm hp hq =>
    rw [add_right_comm _ _ z]
    exact chord ht hm hp.add hq.add
  | refl => exact refl _
  | trans _ _ a b => exact a.trans b

lemma extra (h : Amend x y) : ∃ z : Config S K Ω, z.Good ∧ y = x + z := by
  induction h with
  | chord => exact ⟨_,good_record,rfl⟩
  | refl => exact ⟨_,good_zero,(add_zero _).symm⟩
  | trans _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,h.add k,add_assoc ..⟩

lemma join (h : Amend x y) (k : Amend x z) : ∃ w, Amend y w ∧ Amend z w := by
  obtain ⟨u,_,rfl⟩ := h.extra
  obtain ⟨v,_,rfl⟩ := k.extra
  exact ⟨_,k.add_right u,(add_right_comm x u v) ▸ h.add_right v⟩

lemma pull (h : Amend x y) (a : Ω' → Ω) : Amend (pull a x) (pull a y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,pull_record]
    exact chord ht hm (hp.pull _) (hq.pull _)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

lemma shift (h : Amend x y) (d : ℝ) : Amend (shift d x) (shift d y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,shift_record]
    exact chord ht (by simpa [← add_mul] using mix_site_shift hm d d) (hp.shift d) (hq.shift d)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

end Amend

/-- Conditions sufficient to show free recovery. -/
structure ChordCompatible (P : Config S K Ω → Prop) (c : Config S K Ω → ℝ) : Prop where
  valid {x y : Config S K Ω} : P x → y.Good → P (x+y)
  mono {x y : Config S K Ω} : P x → y.Good → c x ≤ c (x+y)
  free {x : Config S K Ω} {p : S.Site} {A : Type} {g : Ω → A} :
    P x → x.Holds p g → c (x + record p g) = c x
  convex {x y z : Config S K Ω} {t : ℝ} :
    P x → P y → P z → t ∈ Set.Icc 0 1 → Mix t x y z → c z ≤ (1-t)*c x + t*c y

namespace ChordCompatible

variable {P : Config S K Ω → Prop} {c : Config S K Ω → ℝ}

lemma config [NumberField K] [Finite Ω] [Nonempty Ω] (C : Costs S K) (v : Flavor K) :
    ChordCompatible (@Valid S K Ω _) (C.cost v) :=
  ⟨.add,C.mono v,fun a h => C.free v a h,fun a b _ => C.convex v a b⟩

lemma step (a : ChordCompatible P c) (hx : P x) (h : Amend x y) : P y := by
  obtain ⟨_,k,rfl⟩ := h.extra
  exact a.valid hx k

lemma amend (a : ChordCompatible P c) (hx : P x) (h : Amend x y) :
    c x = c y := by
  induction h with
  | @chord x p q m A g t ht hm hp hq =>
    refine le_antisymm (a.mono hx good_record) ?_
    have k := a.convex (a.valid hx good_record) (a.valid hx good_record)
      (a.valid hx good_record) ht ((Mix.refl x).add (.record g hm))
    rwa [a.free hx hp, a.free hx hq, ← add_mul, sub_add_cancel, one_mul] at k
  | refl => rfl
  | trans h _ i j => exact (i hx).trans (j (a.step hx h))

end ChordCompatible

/-- Equivalent up to recovery. -/
def Match (x y : Config S K Ω) : Prop := ∃ z, Amend x z ∧ Amend y z

namespace Match

lemma refl (x : Config S K Ω) : Match x x := ⟨_,.refl _,.refl _⟩
lemma symm (h : Match x y) : Match y x := h.imp fun _ => And.symm

lemma trans (h : Match x y) (k : Match y z) : Match x z := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := k
  obtain ⟨_,i,j⟩ := b.join c
  exact ⟨_,a.trans i,d.trans j⟩

lemma add_right (h : Match x y) (z : Config S K Ω) : Match (x+z) (y+z) := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a.add_right z,b.add_right z⟩

lemma add_left (h : Match x y) (z : Config S K Ω) : Match (z+x) (z+y) := by
  simpa [add_comm _ z] using h.add_right z

lemma add (h : Match x y) {x' y' : Config S K Ω} (k : Match x' y') :
    Match (x+x') (y+y') :=
  (h.add_right x').trans (k.add_left y)

lemma pull (h : Match x y) (a : Ω' → Ω) : Match (pull a x) (pull a y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.pull a,j.pull a⟩

lemma shift (h : Match x y) (d : ℝ) : Match (shift d x) (shift d y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.shift d,j.shift d⟩

lemma prod (h : Match x y) {u v : Config S K Ω'} (k : Match u v) :
    Match (x.prod u) (y.prod v) :=
  (h.pull _).add (k.pull _)

lemma eq_of (h : Match x y) {P : Config S K Ω → Prop} {c : Config S K Ω → ℝ}
    (a : ChordCompatible P c) (hx : P x) (hy : P y) :
    c x = c y := by
  obtain ⟨_,i,j⟩ := h
  exact (a.amend hx i).trans (a.amend hy j).symm

lemma cost [NumberField K] [Finite Ω] [Nonempty Ω] (h : Match x y)
    (C : Costs S K) (v : Flavor K) (hx : x.Valid) (hy : y.Valid) :
    C.cost v x = C.cost v y :=
  h.eq_of (.config C v) hx hy
end Match

/-- Recoverable reading. -/
def RD (x : Config S K Ω) (p : S.Site) (f : Ω → α) : Prop :=
  Match x (x + record p f)

namespace RD

lemma cert (h : RD x p f) : Match x (x + record p f) := h

lemma holds (h : x.Holds p f) : RD x p f :=
  ⟨_,.chord (t := 0) ⟨le_rfl,zero_le_one⟩ (.refl ..) h h,.refl _⟩

lemma record_self : RD (record (K := K) p f) p f := holds holds_record

lemma change_base (h : RD x p f) (k : Match x y) : RD y p f :=
  k.symm.trans (h.cert.trans (k.add_right _))

lemma mono (h : RD x p f) {g : Ω → β}
    (a : ∀ ⦃i j⦄, f i = f j → g i = g j) : RD x p g :=
  (holds (holds_record.add_left.mono a)).change_base h.cert.symm

lemma comp (h : RD x p f) (g : α → β) : RD x p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

lemma add (h : RD x p f) : RD (x+y) p f := by
  unfold RD
  rw [add_right_comm]
  exact h.cert.add_right _

lemma add_left (h : RD y p f) : RD (x+y) p f :=
  add_comm y x ▸ h.add

lemma cert_two (h : RD x p f) {g : Ω → β} {q} (k : RD x q g) :
    Match x (x + record p f + record q g) :=
  h.cert.trans k.add.cert

lemma pair (h : RD x p f) {g : Ω → β} (k : RD x p g) :
    RD x p (fun i => (f i,g i)) :=
  change_base
    (holds (fun i j a => Prod.ext
      (show f i = f j from holds_record.add_left.add a)
      (show g i = g j from holds_record.add_left a)))
    (h.cert_two k).symm

lemma pull (h : RD x p f) (g : Ω' → Ω) : RD (pull g x) p (f ∘ g) := by
  simpa [RD] using h.cert.pull g

lemma shift (h : RD x p f) (d : ℝ) :
    RD (shift d x) (Scene.shift d p) f := by
  simpa [RD] using h.cert.shift d

lemma chord {t : ℝ} {q m} (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
    (hp : RD x p f) (hq : RD x q f) :
    RD x m f :=
  change_base
    ⟨_,.chord ht hm holds_record.add_left.add holds_record.add_left,.refl _⟩
    (hp.cert_two hq).symm

lemma between {a b d : ℝ} (ha : RD x (S.core a) f) (hb : RD x (S.core b) f)
    (hl : a ≤ d) (hr : d ≤ b) :
    RD x (S.core d) f := by
  rcases (hl.trans hr).eq_or_lt with e|h
  · rw [← le_antisymm hl (hr.trans e.ge)]
    exact ha
  have hp := sub_pos.mpr h
  have ht : (d-a)/(b-a) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hp.le, (div_le_one hp).mpr (sub_le_sub_right hr _)⟩
  rw [show d = (1-(d-a)/(b-a))*a+(d-a)/(b-a)*b by field_simp; ring]
  exact chord ht (.core ..) ha hb

lemma separated [Finite Ω]
    (h : ∀ i j, f i ≠ f j →
      ∃ (B : Type) (g : Ω → B), RD x p g ∧ g i ≠ g j) :
    RD x p f := by
  classical
  have key (s : Finset (Ω × Ω)) :
      ∃ (B : Type) (g : Ω → B), RD x p g ∧
        ∀ i j, (i,j) ∈ s → g i = g j → f i = f j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Unit,fun _ => (),holds (fun _ _ _ => rfl), by simp⟩
    | @insert k s _ ih =>
      obtain ⟨i,j⟩ := k
      obtain ⟨_,g,hg,d⟩ := ih
      by_cases a : f i = f j
      · refine ⟨_,g,hg,?_⟩
        simp only [Finset.mem_insert,Prod.mk.injEq]
        rintro r t (⟨rfl,rfl⟩|h')
        · exact fun _ => a
        · exact d r t h'
      · obtain ⟨_,b,hb,c⟩ := h i j a
        refine ⟨_,_,hg.pair hb,?_⟩
        simp only [Finset.mem_insert,Prod.mk.injEq]
        rintro r t (⟨rfl,rfl⟩|h') e
        · exact (c e.2).elim
        · exact d r t h' e.1
  let := Fintype.ofFinite Ω
  obtain ⟨_,_,hg,d⟩ := key Finset.univ
  exact hg.mono fun i j => d i j (Finset.mem_univ _)

end RD

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
