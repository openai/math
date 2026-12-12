module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Integration
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedOpposed

/-!
# Mixed complexes

Diagrams of integral (i.e., additive) complexes
`F(p) → L ← T ⇉ C`, with dichotomy on associated-graded cohomology.
We prove that after décalage and applying an integrator (exact additive
functor preserving quasi-isomorphisms, with a mild boundedness condition),
we get an opposed system. This gives

* strictness on integrated cohomology for F;
* strictness for (décalée) weights on C or any B mapping to C by a
  filtered quasi-isomorphism;
* opposition on any complex vector space identified with the integrated
  cohomology, when the resulting filtrations are linear.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Deligne

variable {J : Type*} [Category* J]
  {F : ℤ → WDiag J} {L T C : WDiag J}

structure IsMixed (f : ∀ p, F p ⟶ L) (t : T ⟶ L) (c d : T ⟶ C) : Prop where
  positiveF (p) : (F p).Positive
  positiveL : L.Positive
  positiveT : T.Positive
  positiveC : C.Positive
  anti {p q} (h : p ≤ q) : ∃ a : F q ⟶ F p, a ≫ f p = f q
  full (m) : ((f 0).gr m).Qiso
  gr_t (m) : (t.gr m).Qiso
  gr_c (m) : (c.gr m).Qiso
  gr_d (m) : (d.gr m).Qiso
  joint (i m n p q) (h : p+q=m+n+1) :
    Joint ((((f p).gr m).app i).H n) ((((f q).gr m).app i).H n)
      (((t.gr m).app i).H n) (((c.gr m).app i).H n) (((d.gr m).app i).H n)

namespace WTower.Hom

variable {A B D : WTower}

lemma Iso.comp {f : B.Hom D} {g : A.Hom B} (hf : f.Iso) (hg : g.Iso) : (f.comp g).Iso where
  tot n := (hf.tot n).comp (hg.tot n)
  W m n := (hf.W m n).comp (hg.W m n)
  gr m n := (hf.gr m n).comp (hg.gr m n)

lemma Iso.inv_isIso {f : A.Hom B} (hf : f.Iso) : hf.inv.Iso where
  tot n := ((hf.tot n).of_comp_iff' _).mp
    (by rw [show _ ∘ _ = id from funext (hf.inv_tot n)]; exact bijective_id)
  W m n := ((hf.W m n).of_comp_iff' _).mp
    (by rw [show _ ∘ _ = id from funext (hf.inv_W m n)]; exact bijective_id)
  gr m n := ((hf.gr m n).of_comp_iff' _).mp
    (by rw [show _ ∘ _ = id from funext (hf.inv_gr m n)]; exact bijective_id)

end WTower.Hom

namespace IsMixed

open WTower

variable {f : ∀ p, F p ⟶ L} {t : T ⟶ L} {c d : T ⟶ C}
    (h : IsMixed f t c d) (I : Integrator J)

include h

lemma t_iso : (I.towerMap t).Iso :=
  I.iso h.positiveT h.positiveL t h.gr_t

lemma c_iso : (I.towerMap c).Iso :=
  I.iso h.positiveT h.positiveC c h.gr_c

lemma d_iso : (I.towerMap d).Iso :=
  I.iso h.positiveT h.positiveC d h.gr_d


@[implicit_reducible] def side (u : T ⟶ C) (hu : (I.towerMap u).Iso) :
    Side (I.tower C) where
  obj p := I.tower (F p)
  f p := ((I.towerMap u).comp (h.t_iso I).inv).comp (I.towerMap (f p))
  regular p := I.regular (h.positiveF p)
  anti _ _ k := by
    obtain ⟨a,ha⟩ := h.anti k
    refine ⟨I.towerMap a, ?_⟩
    rw [← ha, I.tower_comp]
    rfl
  full := (hu.comp (h.t_iso I).inv_isIso).comp
    (I.iso (h.positiveF _) h.positiveL _ h.full)


lemma opposed :
    Opposed (h.side I c (h.c_iso I)) (h.side I d (h.d_iso I)) where
  regular := I.regular h.positiveC
  joint w n p q k :=
    (I.diagonal_joint _ _ _ _ _ w (fun i j => h.joint i _ j p q (by omega)) n).bijective_pair
      _ ((h.t_iso I).inv_gr w n)


lemma injective_F (p n) : Injective (I.hmap (f p).tot n) :=
  fun _ _ e => (h.opposed I).inj_tot p n
    (congrArg (fun x => (I.towerMap c).tot n ((h.t_iso I).inv.tot n x)) e)

lemma injective_inc (w n) : Injective (I.hmap (C.dec.inc w) n) :=
  (h.opposed I).degenerates.inc (I.regular h.positiveC) w n

variable {B : WDiag J} (b : B ⟶ C) (hB : B.Positive) (hb : ∀ m, (b.gr m).Qiso)

include hB hb in
lemma injective_W (w n) :
    Injective (I.hmap (B.dec.inc w) n) :=
  ((I.iso hB h.positiveC b hb).degenerates (h.opposed I).degenerates).inc (I.regular hB) w n


/-! ### Recognizing opposed filtrations -/

private lemma side_lift (u : T ⟶ C) (hu : (I.towerMap u).Iso) (p n) (z : I.H n T.tot) :
    (∃ y, I.hmap (f p).tot n y = I.hmap t.tot n z) ↔
      ∃ y, ((h.side I u hu).f p).tot n y = I.hmap u.tot n z := by
  refine exists_congr fun y => ?_
  change (I.towerMap (f p)).tot n y = (I.towerMap t).tot n z ↔
    (I.towerMap u).tot n ((h.t_iso I).inv.tot n ((I.towerMap (f p)).tot n y)) =
    (I.towerMap u).tot n z
  rw [(hu.tot n).1.eq_iff, ← ((h.t_iso I).tot n).1.eq_iff (b := z),
    (h.t_iso I).inv_tot]

include hB hb in
theorem identify {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B.tot) {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap (B.dec.inc w) n y = e x)
    (hp : ∀ p x z, I.hmap c.tot n z = I.hmap b.tot n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (f p).tot n y = I.hmap t.tot n z))
    (hq : ∀ p x z, I.hmap d.tot n z = I.hmap b.tot n (e x) →
      (x ∈ Q p ↔ ∃ y, I.hmap (f p).tot n y = I.hmap t.tot n z)) :
    Groups.IsOpposed W P Q := by
  have hi := I.iso hB h.positiveC b hb
  refine (h.opposed I).isOpposed (e.trans (AddEquiv.ofBijective _ (hi.tot n))) ?_ ?_ ?_
  · intro w x
    rw [hw]
    refine ⟨?_,?_⟩
    · rintro ⟨y,hy⟩
      exact ⟨_, ((I.towerMap b).inc w n y).trans (congrArg _ hy)⟩
    · rintro ⟨y,hy⟩
      obtain ⟨y,rfl⟩ := (hi.W w n).2 y
      exact ⟨y,(hi.tot n).1 (((I.towerMap b).inc w n y).symm.trans hy)⟩
  · intro p x
    obtain ⟨z,hz⟩ := ((h.c_iso I).tot n).2 ((I.towerMap b).tot n (e x))
    exact (hp p x z hz).trans ((h.side_lift I c (h.c_iso I) p n z).trans
      (exists_congr fun _ => iff_of_eq (congrArg _ hz)))
  · intro p x
    obtain ⟨z,hz⟩ := ((h.d_iso I).tot n).2 ((I.towerMap b).tot n (e x))
    exact (hq p x z hz).trans ((h.side_lift I d (h.d_iso I) p n z).trans
      (exists_congr fun _ => iff_of_eq (congrArg _ hz)))

end IsMixed
end OAI.NumberTheory.Transcendence.Deligne
