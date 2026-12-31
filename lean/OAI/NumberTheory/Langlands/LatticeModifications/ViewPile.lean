module

public import OAI.NumberTheory.Langlands.LatticeModifications.Views
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Block

/-!
# Viewing biproduct cuts

Both `Press.View` and the battery version `Plate.View` operate
entry-by-entry on direct sums.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Filter Topology

variable {ι κ : Type} [Finite ι] [Finite κ]
variable {K N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C}

namespace Palet

variable {X : ι → K} {Y : κ → K}

/-- Reassemble a cut. -/
def compile (G : Palet N C) (F : AF K N) (a : ∀ i, G.Cut (F (X i))) :
    G.Cut (F (bipro X)) :=
  G.pile (F.mapBipro (biproData X)) a

theorem compiled (F : AF K N) (a : ∀ i, G.Cut (F (X i))) :
    G.Piled (F.mapBipro (biproData X)) a (G.compile F a) :=
  G.piled ..

theorem cost_compile (F : AF K N) {a : ∀ i, G.Cut (F (X i))}
    {b : ∀ k, G.Cut (F (Y k))} (f : ∀ k i, Mor (X i) (Y k)) :
    G.cost (G.compile F a) (F.map (bipro.matrix f)) (G.compile F b) =
      G.charge a (fun k i => F.map (f k i)) b := by
  refine ((compiled F a).cost (compiled F b) _).trans ?_
  congr 1
  funext k i
  rw [← bipro.entry_matrix f k i, bipro.entry, AF.map_seq, AF.map_seq]
  rfl

end Palet

namespace Mirror

section Dye
variable {N' C' : Ac.{0}} [Tensor N'] [Abel C'] [Measured C']
variable {X : ι → N} {P : BiproData X} {a : ∀ i, G.Cut (X i)} {A : G.Cut P.obj}

theorem Shelf.piled (S : Shelf G) (h : G.Piled P a A) (ha : ∀ i, S.sal (a i)) :
    S.sal A := by
  let := Fintype.ofFinite ι
  rw [h.value, Palet.pile]
  exact Finset.sup_induction (p := S.sal) (S.bot _) (fun _ hx _ hy => S.sup hx hy)
     (fun i _ => S.map _ (ha i))

theorem Shelf.compile (S : Shelf G) {F : AF K N} {X : ι → K}
    {a : ∀ i, G.Cut (F (X i))} (ha : ∀ i, S.sal (a i)) :
    S.sal (G.compile F a) :=
  S.piled (Palet.compiled F a) ha

variable {H : Palet N' C'} {S : Shop G} (d : Dye S H)

theorem Dye.piled (h : G.Piled P a A) (ha : ∀ i, S.sal (a i)) :
    H.Piled (d.f.toAF.mapBipro P) (fun i => d.sp (a i)) (d.sp A) :=
  ⟨fun i => d.leads (ha i) (S.piled h ha) (h.incl i),
   fun i => d.leads (S.piled h ha) (ha i) (h.proj i)⟩

theorem Dye.charge {Y : κ → N} {b : ∀ k, G.Cut (Y k)}
    (ha : ∀ i, S.sal (a i)) (hb : ∀ k, S.sal (b k)) (f : ∀ k i, Mor (X i) (Y k)) :
    H.charge (fun i => d.sp (a i)) (fun k i => d.f.map (f k i)) (fun k => d.sp (b k)) / H.W ≤
      G.charge a f b / G.W := by
  have ea := d.piled (G.block_piled a) ha
  have eb := d.piled (G.block_piled b) hb
  erw [← Palet.cost_compile d.f.toAF]
  unfold Palet.compile
  erw [← ea.value, ← eb.value]
  exact d.cost _ (S.piled (G.block_piled a) ha) (S.piled (G.block_piled b) hb)

end Dye

variable {I : Type} {U : UFrame I} {A : I → Gear}

namespace Loom

variable (L : Loom U A)

abbrev part (i) : AF L.P.cat (A i).N := L.P.incl.seq (Ac.eval _ i)

variable {X : ι → L.P.cat} {P : BiproData X} {s : ∀ j, L.Fam (X j)} {t : L.Fam P.obj}

theorem piled (h : ∀ᶠ i in U.f, (A i).c.Piled ((L.part i).mapBipro P)
    (fun j => s j i) (t i)) :
    L.H.c.Piled (L.e.toAF.mapBipro P)
      (fun j => L.knit (X j) (s j)) (L.knit P.obj t) :=
  ⟨fun j => L.leads (P.incl j) _ _ (h.mono fun _ hi => hi.incl j),
   fun j => L.leads (P.proj j) _ _ (h.mono fun _ hi => hi.proj j)⟩

theorem compile_knit (s : ∀ j, L.Fam (X j)) :
    L.H.c.compile L.e.toAF (fun j => L.knit (X j) (s j)) =
      L.knit (bipro X) (fun i => (A i).c.compile (L.part i) fun j => s j i) :=
  (L.piled (P := biproData X) (s := s) (.of_forall fun _ => Palet.compiled _ _)).value.symm

theorem charge {Y : κ → L.P.cat} (s : ∀ j, L.Fam (X j))
    (f : ∀ k j, Mor (X j) (Y k)) (t : ∀ k, L.Fam (Y k)) :
    Tendsto (fun i => (A i).c.charge (fun j => s j i)
        (fun k j => (L.part i).map (f k j)) (fun k => t k i) / (A i).c.W) U.f
      (𝓝 (L.H.c.charge (fun j => L.knit (X j) (s j))
        (fun k j => L.e.map (f k j)) (fun k => L.knit (Y k) (t k)) / L.H.c.W)) := by
  erw [← Palet.cost_compile L.e.toAF]
  rw [L.compile_knit, L.compile_knit]
  apply (L.cost (bipro.matrix f)
    (fun i => (A i).c.compile (L.part i) fun j => s j i)
    (fun i => (A i).c.compile (L.part i) fun k => t k i)).congr
  intro i
  erw [← Palet.cost_compile (L.part i)]
  rfl

end Loom

variable [Tensor K]

namespace Press

variable {D : Depot G} {F : TFun K N} {J : (i : I) → TFun K (A i).N}
variable {M : Press D F U A J} {X : ι → K} {P : BiproData X}

section

variable {s : ∀ j, G.Cut (F (X j))} {t : G.Cut (F P.obj)}
variable {s' : ∀ i j, (A i).c.Cut (J i (X j))} {t' : ∀ i, (A i).c.Cut (J i P.obj)}

theorem View.piled (v : ∀ j, M.View (X j) (s j) (fun i => s' i j)) (hs : ∀ j, D.sal (s j))
    (h : G.Piled (F.toAF.mapBipro P) s t)
    (h' : ∀ i, (A i).c.Piled ((J i).toAF.mapBipro P) (s' i) (t' i)) :
    M.View P.obj t t' := by
  let Q := M.script.write.toAF.mapBipro P
  let Q' := M.p.b.toAF.mapBipro P
  have hs' : D.g.Piled Q s t := ⟨h.incl, h.proj⟩
  have old := M.p.d.piled hs' hs
  have new := M.p.loom.piled (P := Q') (s := fun j i => s' i j) (t := t')
    (.of_forall fun i => ⟨(h' i).incl, (h' i).proj⟩)
  exact (old.natural new (fun j => (v j).moves) (M.p.agree.app P.obj).hom_isIso
    (fun i => M.p.agree.natural (P.incl i))).eq.symm

theorem View.compile (v : ∀ j, M.View (X j) (s j) (fun i => s' i j)) (hs : ∀ j, D.sal (s j)) :
    M.View (bipro X) (G.compile F.toAF s) (fun i => (A i).c.compile (J i).toAF (s' i)) :=
  View.piled (P := biproData X) v hs (Palet.compiled ..) (fun _ => Palet.compiled ..)

end

namespace Plate

variable {E : N} {V : ∀ i, (A i).N} {T : M.Plate E V}
variable {s : ∀ j, G.Cut (F (X j) ⊗ₒ E)} {t : G.Cut (F P.obj ⊗ₒ E)}
variable {s' : ∀ i j, (A i).c.Cut (J i (X j) ⊗ₒ V i)}
variable {t' : ∀ i, (A i).c.Cut (J i P.obj ⊗ₒ V i)}

theorem View.piled (v : ∀ j, T.View (X j) (s j) (fun i => s' i j))
    (hs : ∀ j, D.sal (s j))
    (h : G.Piled ((F.toAF.seq (tRight E)).mapBipro P) s t)
    (h' : ∀ i, (A i).c.Piled (((J i).toAF.seq (tRight (V i))).mapBipro P) (s' i) (t' i)) :
    T.View P.obj t t' := by
  let Q := (M.script.write.toAF.seq (tRight (D.ink.of E))).mapBipro P
  let Q' := (M.p.b.toAF.seq (tRight T.w)).mapBipro P
  have hs' : D.g.Piled Q s t := ⟨h.incl, h.proj⟩
  have old := (M.p.d.piled hs' hs).wr T.sp
  have new := M.p.loom.piled (P := Q') (s := fun j i => s' i j) (t := t')
    (.of_forall fun i => ⟨(h' i).incl, (h' i).proj⟩)
  exact (old.natural new (fun j => (v j).moves) (T.link P.obj).hom_isIso
    (fun i => T.link_nat (P.incl i))).eq.symm

theorem View.compile (v : ∀ j, T.View (X j) (s j) (fun i => s' i j))
    (hs : ∀ j, D.sal (s j)) :
    T.View (bipro X) (G.compile (F.toAF.seq (tRight E)) s)
      (fun i => (A i).c.compile ((J i).toAF.seq (tRight (V i))) (s' i)) :=
  View.piled (P := biproData X) v hs (Palet.compiled ..) (fun _ => Palet.compiled ..)

theorem View.charge {Y : κ → K} {t : ∀ k, G.Cut (F (Y k) ⊗ₒ E)}
    {t' : ∀ i k, (A i).c.Cut (J i (Y k) ⊗ₒ V i)}
    (v : ∀ j, T.View (X j) (s j) (fun i => s' i j))
    (w : ∀ k, T.View (Y k) (t k) (fun i => t' i k))
    (hs : ∀ j, D.sal (s j)) (ht : ∀ k, D.sal (t k)) (f : ∀ k j, Mor (X j) (Y k)) :
    ∃ r ≤ G.charge s (fun k j => F.map (f k j) ▷ₐ E) t / G.W,
      Tendsto (fun i => (A i).c.charge (s' i) (fun k j => (J i).map (f k j) ▷ₐ V i) (t' i)
          / (A i).c.W) U.f (𝓝 r) := by
  obtain ⟨r,hr,h⟩ := View.cost (View.compile v hs) (View.compile w ht)
    (D.compile hs) (D.compile ht) (bipro.matrix f)
  refine ⟨r, ?_, h.congr fun i => ?_⟩
  · exact hr.trans_eq (congrArg (· / G.W) (Palet.cost_compile _ _))
  · exact congrArg (· / (A i).c.W) (Palet.cost_compile _ _)

theorem view_top (T : M.Plate E V) (Y : K) : T.View Y ⊤ (fun _ => ⊤) := by
  erw [View, Loom.top, Dye.top, Palet.wr_top, Palet.map_top]
  exact IsoA.hom_isIso _

theorem view_bot (T : M.Plate E V) (Y : K) : T.View Y ⊥ (fun _ => ⊥) := by
  erw [View, Loom.bot, Dye.bot, Palet.wr_bot, Palet.map_bot]

end Plate
end Press
end Mirror
end OAI.NumberTheory.Langlands.LatticeModifications
