module

public import OAI.NumberTheory.Langlands.Roofs
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod

/-!
# Lifting a countable path of arrows through roofs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory Limits Preadditive


variable {C D : TriCat}

private lemma exchange {X Y Z X' Z' : C} {a : X ⟶ Y} {b : Y ⟶ Z}
    {u : X' ⟶ Y} {v : Y ⟶ Z'} (h : C.tri a b) (t : C.tri u v)
    (i : IsIso (u ≫ b)) : IsIso (a ≫ v) := by
  obtain ⟨r,g⟩ := h.splits_iff.mpr
    ⟨inv (u ≫ b) ≫ u,(Category.assoc ..).trans (IsIso.inv_hom_id _)⟩
  obtain ⟨s,f⟩ := t.splits ⟨b ≫ inv (u ≫ b),(Category.assoc ..).symm.trans
    (IsIso.hom_inv_id _)⟩
  let p := 𝟙 Y - b ≫ inv (u ≫ b) ≫ u
  have e : u ≫ p = 0 := by
    dsimp [p]
    rw [comp_sub,← Category.assoc,IsIso.hom_inv_id_assoc,Category.comp_id,sub_self]
  have d : p ≫ b = 0 := by
    dsimp [p]
    simp
  obtain ⟨m,k⟩ := h.lift d
  have er : m = p ≫ r := by rw [← k,Category.assoc,g,Category.comp_id]
  obtain ⟨n,z⟩ := t.desc (show u ≫ m = 0 by rw [er, ← Category.assoc,e,zero_comp])

  refine ⟨n,?_,?_⟩
  · rw [Category.assoc,z,er,← Category.assoc]
    simp [p,h.comp_assoc,g]
  · rw [← Category.id_comp n,← f,Category.assoc _ _ n,z,Category.assoc,← Category.assoc m,k]
    simp [p,t.comp,f]

variable {q : C ⥤ D} {neg : C → Prop}

private lemma ferry (h : Fractions neg q) (t : TriCat.Exact q)
    {X Y : C} {N : D} (f : X ⟶ Y) (a : q.obj X ⟶ N) (g : N ⟶ q.obj Y)
    (e : a ≫ g = q.map f) :
    ∃ (Z : C) (b : X ⟶ Z) (d : Z ⟶ Y) (i : N ≅ q.obj Z),
      b ≫ d = f ∧ a ≫ i.hom = q.map b ∧ i.hom ≫ q.map d = g := by
  obtain ⟨W,l,k,r⟩ : ∃ (W : C) (l : W ⟶ Y) (k : q.obj W ≅ N), k.hom ≫ g = q.map l := by
    obtain ⟨V,⟨i⟩⟩ := h.essSurj.mem_essImage N
    obtain ⟨W,s,l,_,r⟩ := h.roof (i.hom ≫ g)
    exact ⟨W,l,asIso (q.map s) ≪≫ i,(Category.assoc ..).trans r⟩
  obtain ⟨V,s,u,i,rs⟩ := h.roof (a ≫ k.inv)
  have a' : q.map u ≫ k.hom = q.map s ≫ a := by simp [← rs]
  have m : q.map (u ≫ l) = q.map (s ≫ f) := by
    rw [q.map_comp,q.map_comp,← r,← e, ← Category.assoc,a',Category.assoc]

  obtain ⟨P,p,ip,pp⟩ := h.cancel_src m
  let U := W ⊞ X
  let j : W ⟶ U := biprod.inl
  let m : X ⟶ U := biprod.inr
  let y := biprod.desc l f
  let step := p ≫ s ≫ m - p ≫ u ≫ j
  have sy : step ≫ y = 0 := by
    simp [step,m,j,y,pp]
  obtain ⟨Z,c,hc⟩ := C.cone step
  obtain ⟨d,hd⟩ := hc.desc sy
  have : IsIso (q.map (j ≫ c)) := by
    rw [q.map_comp]
    apply exchange (t (C.biprod_tri W X)) (t hc)
    rw [← q.map_comp, show step ≫ biprod.snd = p ≫ s by simp [step,m,j], q.map_comp]
    infer_instance
  refine ⟨Z,m ≫ c,d,k.symm ≪≫ asIso (q.map (j ≫ c)), ?_, ?_, ?_⟩
  · rw [Category.assoc,hd]
    exact biprod.inr_desc ..
  · have t : (p ≫ s) ≫ (m ≫ c) = (p ≫ u) ≫ (j ≫ c) := by
      have v := hc.comp
      simp only [step,sub_comp,Category.assoc] at v
      simpa using sub_eq_zero.mp v
    change a ≫ k.inv ≫ q.map (j ≫ c) = _
    rw [← Category.assoc, ← cancel_epi (q.map s), ← Category.assoc, rs,
      ← cancel_epi (q.map p), ← Category.assoc, ← Category.assoc, ← q.map_comp, ← q.map_comp,
      ← q.map_comp, ← q.map_comp,t]
  · change (k.inv ≫ q.map (j ≫ c)) ≫ _ = _
    rw [Category.assoc,← q.map_comp,Category.assoc,hd, show j ≫ y = l from biprod.inl_desc ..,← r]
    simp

theorem canopy (h : Fractions neg q) (t : TriCat.Exact q)
    (Y : ℕ → C) (y : ∀ n, Y n ⟶ Y (n+1))
    (N : ℕ → D) (a : ∀ n, N n ⟶ N (n+1)) (g : ∀ n, N n ⟶ q.obj (Y n))
    (e : ∀ n, a n ≫ g (n+1) = g n ≫ q.map (y n)) :
    ∃ (Z : ℕ → C) (b : ∀ n, Z n ⟶ Z (n+1)) (d : ∀ n, Z n ⟶ Y n)
      (i : ∀ n, N n ≅ q.obj (Z n)),
      (∀ n, b n ≫ d (n+1) = d n ≫ y n) ∧
      (∀ n, a n ≫ (i (n+1)).hom = (i n).hom ≫ q.map (b n)) ∧
      ∀ n, (i n).hom ≫ q.map (d n) = g n := by
  let S n := Σ Z, Σ d : Z ⟶ Y n, {i : N n ≅ q.obj Z // i.hom ≫ q.map d = g n}
  have init : Nonempty (S 0) := by
    have := t.additive
    obtain ⟨Z,_,d,i,_,_,hi⟩ := ferry h t (0 : Y 0 ⟶ Y 0) 0 (g 0) (by simp)
    exact ⟨Z,d,i,hi⟩
  have step (n) (s : S n) :
      ∃ (r : S (n+1)) (b : s.1 ⟶ r.1),
        b ≫ r.2.1 = s.2.1 ≫ y n ∧
        a n ≫ r.2.2.1.hom = s.2.2.1.hom ≫ q.map b := by

    obtain ⟨Z,d,i,k⟩ := s
    obtain ⟨W,b,d',i',hd,ha,hg⟩ :=
      ferry h t (d ≫ y n) (i.inv ≫ a n) (g (n+1)) (by simp [e,← k])
    exact ⟨⟨W,d',i',hg⟩,b,hd,show a n ≫ i'.hom = i.hom ≫ q.map b by simp [← ha]⟩
  choose r b k using step
  let s : ∀ n, S n := Nat.rec init.some r
  exact ⟨fun n => (s n).1,fun n => b n (s n),fun n => (s n).2.1,
    fun n => (s n).2.2.1,fun n => (k n (s n)).1,fun n => (k n (s n)).2,
    fun n => (s n).2.2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
