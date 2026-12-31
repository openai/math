module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fired
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Carbon
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.LatticeModifications.RunCost
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.TwineBeats
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Opening spigots

An open spigot has a receipt at full parameter and beats all
rank-one probes.

Along a bare cube axis with empty word, twisted probes are perfect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fire

open Palet Cube Mirror
open scoped Ac

variable {G : Gear} {X Y Z : G.N}

lemma map_full {f : Mor X Y} {g : Mor Y X} (h : g ≫ₐ f = aid _)
    (D : G.N) : G.c.map (f ▷ₐ D) ⊤ = ⊤ := by
  apply top_unique
  have l := G.c.map_mono (f ▷ₐ D)
    (le_top (a := G.c.map (g ▷ₐ D) ⊤))
  rwa [← Palet.map_seq,← wr_seq,h,tMap_aid,map_aid] at l

lemma Open.tenant {x : Spigot Y} (h : Open G.c.rank x) (L : Shelf G.c) :
    Custodian.Tenant L (tUnit G.N) ⊤ x := by
  obtain ⟨V,v,f,⟨g,hf⟩,hv,rfl⟩ := h
  let e := tUnit G.N
  obtain ⟨p,hi,hp⟩ := reads_unit hv (tLUnit e)
  let f' := f ▷ₐ (e ⊗ₒ e)
  refine ⟨L.top _,G.c.unit_rank,e,V,G.c.unit_rank,p ≫ₐ f' ≫ₐ (tAssoc ..).inv,
    .inl trivial,?_,?_⟩
  · rw [Palet.map_seq,G.c.map_top hi,Palet.map_seq,map_full hf,
      G.c.map_top (tAssoc ..).inv_isIso,wr_top]
  · rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
    obtain ⟨w,hw,D,hd,i,j,h⟩ := hp
    refine ⟨w,hw,D,hd,i,j,?_⟩
    simp only [Spigot.post,f']
    rw [wr_seq]
    trans (v.val ≫ₐ V ◁ₐ j.hom ≫ₐ (tAssoc ..).inv) ≫ₐ
      (f ▷ₐ (e ⊗ₒ e)) ▷ₐ _
    · strings
    · rw [h]
      simp only [Mor.seq_assoc]

lemma Open.beats [SemiRotorKit.{0,0}] (on_ : G.On) {x : Spigot Y} (h : Open G.c.rank x)
    (y : Spigot Y) (hy : G.c.rank y.carrier = 1) : G.c.Beats x y := by
  obtain ⟨V,v,f,⟨g,hf⟩,hv,rfl⟩ := h
  have s := (Gadget.rotor_star on_.toReady hv).jet f
  rw [map_full hf] at s
  exact s.beats y ⟨hy,y.carrier,hy,(tLUnit _).symm, by rw [wr_top]; exact le_top⟩

/-- Beats a probe representing an isomorphism. -/
def Spark (x : Spigot Y) : Prop :=
  ∃ y, G.c.Beats x y ∧ y.val.IsIso

lemma Open.spark [SemiRotorKit.{0,0}] (on_ : G.On) {x : Spigot Y}
    (h : Open G.c.rank x) (i : IsoA (tUnit G.N) Y) : Spark x :=
  let e := i.trans (tRUnit _).symm
  ⟨⟨_,e.hom⟩,h.beats on_ _ G.c.unit_rank,e.hom_isIso⟩

lemma plug_iso {D E : G.N} {w : Mor D (Y ⊗ₒ E)} (hw : w.IsIso)
    {f : Mor (X ⊗ₒ Y) Z} (hf : f.IsIso) : (plug w f).IsIso :=
  ((tLeft _).map_isIso hw).seq ((tAssoc ..).inv_isIso.seq ((tRight _).map_isIso hf))

lemma Spark.twine {x : Spigot X} {y : Spigot Y} (hx : Spark x) (hy : Spark y)
    {f : Mor (X ⊗ₒ Y) Z} (hf : f.IsIso) : Spark (Spigot.twine f x y) := by
  obtain ⟨x',xs,xi⟩ := hx
  obtain ⟨y',ys,yi⟩ := hy
  refine ⟨_,xs.twine f ys,(xi.iso.tensor yi.iso).hom_isIso.seq ?_⟩
  exact (tAssoc ..).hom_isIso.seq (plug_iso ((tAssoc ..).inv_isIso.seq
    (((tRight _).map_isIso (tBraid ..).hom_isIso).seq (tAssoc ..).hom_isIso)) hf)

variable {B : Badges} {b : Book G.N Badge}

lemma unit_step (v : b.Valid B) {A} (h : A ⊆ B) : (b.mul A ∅ A).IsIso :=
  Mor.IsIso.of_seq_right
    (show (b.v A ◁ₐ b.unit ≫ₐ _).IsIso by rw [v.runit h]; exact (tRUnit _).hom_isIso)
    ((tLeft _).map_isIso v.unit_iso)

lemma spark_twisted [SemiRotorKit.{0,0}] (on_ : G.On) (v : b.Valid B) {A x m}
    (h : b.Twisted (fun _ x => Open G.c.rank x) m A x) (e : A = ∅) : Spark x := by
  induction h with
  | atom o =>
    subst e
    exact o.spark on_ v.unit_iso.iso
  | @pair A B C _ _ _ _ cat _ _ l r =>
    subst e
    have ea := Finset.subset_empty.mp cat.left
    have eb := Finset.subset_empty.mp cat.right
    subst A B
    exact (l rfl).twine (r rfl) (unit_step v (Finset.empty_subset _))

variable {n : ℕ}

lemma Spark.plug {α : Type} {P : α → G.N} {x : ∀ j, Spigot (P j)}
    {r : Mixer P} (runs : r.Runs G.c.rank x) {j} (s : Spark (x j))
    {f : Mor (X ⊗ₒ P j) Z} (hf : f.IsIso) :
    G.c.rank (Z ⊗ₒ r.C) ≤ G.c.counter.cost (Palet.plug (r.send j) f) := by
  obtain ⟨y,t,e⟩ := s
  have p := Mixer.Runs.cost (G := G.c) runs j ⊤ f ⊥
  rw [wr_top,wr_bot] at p
  rw [cost_counter,p,le_div_iff₀ G.c.pos]
  apply le_trans _ (t.le ..)
  rw [fee,wr_top,wr_bot,cost,size_bot,sup_bot_eq,sub_zero,
    G.c.map_top (plug_iso e hf),size_top,
    G.c.isRank.tensor,G.c.isRank.tensor,t.rank',runs.one,mul_comm]

/-- Price through an empty axis. -/
lemma empty_axis [SemiRotorKit.{0,0}] (on_ : G.On) (v : b.Valid B)
    {A : Vtx n → Badges} {Y : Fin n → Badges}
    {m r} (wind : Wind b G.c.rank m Y r)
    (sub : ∀ s, A s ⊆ B)
    (step : ∀ s t j, Step s t j → CatWords (A s) (Y j) (A t))
    (j) (emp : Y j = ∅)
    (k) :
    presses G.c.counter b A r k ≤ 0 := by
  obtain ⟨x,runs,tw⟩ := wind
  have spark : Spark (x j) := spark_twisted on_ v ((tw j).mono fun _ _ h => h.1) emp
  apply G.c.perfect _ _ j
  intro s t h
  have eq := (step s t j h).eq
  rw [emp,Finset.union_empty] at eq
  have iso : (b.mul (A s) (Y j) (A t)).IsIso := by
    rw [emp,← eq]
    exact unit_step v (sub _)
  have edge : bolt b A r s t h.edge = Palet.plug (r.send j) (b.mul _ _ _) :=
    clip_step (fun s t j _ => b.mul (A s) (Y j) (A t)) r h
  have eq' : G.c.rank (b.v (A s) ⊗ₒ r.C) = G.c.rank (b.v (A t) ⊗ₒ r.C) := by rw [eq]
  rw [edge,eq']
  exact ⟨rfl,spark.plug runs iso⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fire
