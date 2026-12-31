module

public import OAI.NumberTheory.Langlands.SerreFractions
public import OAI.NumberTheory.Langlands.BiAF

/-!
# Bifunctors out of localizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Serre.Data.RightFrac

open scoped Ac

variable {A B D : Ac} {d : Data A} {e : Data B}
  {W : {X Y : A} → Mor X Y → Prop} {V : {X Y : B} → Mor X Y → Prop}
  (r : d.RightFrac W) (s : e.RightFrac V)

section

variable (G : BiAF A B D) (h : ∀ X, (G.left X).Inverts V)

/-- Descend a bifunctor on the second argument. -/
@[instance_reducible] def descSecond : BiAF A e.cat D :=
  BiAF.ofAT (fun X => s.desc (G.left X) (h X))
    (fun {X X'} f => ⟨fun Y => G.map f (aid (C := B) Y), by
      apply s.natural (s.desc _ (h X)) (s.desc _ (h X'))
        (fun Y => G.map f (aid (C := B) Y))
      intro Y Y' g
      rw [s.desc_map, s.desc_map]
      exact (G.leftAT f).natural g⟩)
    G.map_aid
    (fun f f' Y => by
      change G.map (f ≫ₐ f') (aid (C := B) Y) = G.map f _ ≫ₐ G.map f' _
      erw [← G.map_seq, Mor.aid_seq])
    (fun f f' _ => G.add_map f f' _)

theorem descSecond_map {X X' : A} {Y Y' : B} (f : Mor X X') (g : Mor Y Y') :
    (s.descSecond G h).map f (e.F.map g) = G.map f g := by
  change G.map f (aid Y) ≫ₐ (s.desc (G.left X') (h X')).map (e.F.map g) = _
  rw [s.desc_map]
  change _ ≫ₐ G.map (aid X') g = _
  rw [← G.map_seq, Mor.seq_aid, Mor.aid_seq]

end

section

variable (G : BiAF A B D) (l : ∀ X, (G.left X).Inverts V) (m : ∀ Y, (G.right Y).Inverts W)

/-- Descend a bifunctor on both arguments. -/
@[instance_reducible] def descBi : BiAF d.cat e.cat D :=
  (r.descSecond (s.descSecond G l).flip fun Y => by
    intro X X' f wf
    change ((s.descSecond G l).map f (e.F.map (aid (C := B) Y))).IsIso
    erw [s.descSecond_map]
    exact m Y wf).flip

theorem descBi_map {X X' : A} {Y Y' : B} (f : Mor X X') (g : Mor Y Y') :
    (r.descBi s G l m).map (d.F.map f) (e.F.map g) = G.map f g := by
  unfold descBi BiAF.flip
  dsimp only
  rw [r.descSecond_map]
  exact s.descSecond_map G l f g

end

theorem iso_map (G : BiAF A B D) {X X' : A} {Y Y' : B}
    {f : Mor X X'} {g : Mor Y Y'} (hf : f.IsIso) (hg : g.IsIso) : (G.map f g).IsIso :=
  (G.iso hf.iso hg.iso).hom_isIso

include r s in
theorem naturalBi (G H : BiAF d.cat e.cat D)
    (a : ∀ X Y, Mor (G X Y) (H X Y))
    (nat : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
      G.map (d.F.map f) (e.F.map g) ≫ₐ a _ _ = a _ _ ≫ₐ H.map (d.F.map f) (e.F.map g))
    {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    G.map f g ≫ₐ a _ _ = a _ _ ≫ₐ H.map f g := by
  obtain ⟨_, i, j, wi, h⟩ := r.roof f
  obtain ⟨_, k, l, wk, h'⟩ := s.roof g
  exact natural_step (iso_map G (r.inverts wi) (s.inverts wk))
    (by rw [← G.map_seq, h, h']) (by rw [← H.map_seq, h, h']) (nat i k) (nat j l)

end OAI.NumberTheory.Langlands.Serre.Data.RightFrac
