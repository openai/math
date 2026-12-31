module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.InTune
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Draft

/-!
# Uniform approximate rewrites
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

lemma send_iSup {F L M A : Type} [CompleteLattice L] [CompleteLattice M]
    [FunLike F L M] [SupBotHomClass F L M] [Finite A]
    (f : F) (x : A → L) : f (⨆ d, x d) = ⨆ d, f (x d) := by
  let := Fintype.ofFinite A
  rw [← Finset.sup_univ_eq_iSup,map_finset_sup,Finset.sup_univ_eq_iSup]
  rfl

lemma Shard.see_iSup {P : ℕ → Palette} {A : Type} [Finite A]
    (x : ∀ i, A → (P i).Single) :
    ordinary.see (fun i => ⨆ d, x i d) = ⨆ d, ordinary.see (fun i => x i d) := by
  have e : (fun i => ⨆ d, x i d) = ⨆ d, fun i => x i d :=
    funext fun _ => by rw [iSup_apply]
  rw [e]
  exact send_iSup ordinary.seeHom _

namespace Draft

variable {s : Song Q} {D : W.Kiosk}

def patch (x : Draft s D) (f : s.A → D.H.Single) :=
  ⨆ d, D.hs (f d) ⊓ x.cut {d}

/-- Every cell of y has a cheap rewrite in terms of x and horizontal cuts. -/
def Patched (x y : Draft s D) (ε : ℝ) : Prop :=
  ∀ C, ∃ f, dist (x.patch f) (y.cut C) ≤ ε

end Draft

namespace Tour

variable {a b c : Tour W} {s : Song Q}
  {x : Label a.S s.A} {X : ∀ i, Draft s (a.d i)}

lemma Reps.send (f : a.Maps b) (e : a.Reps X x) :
    b.Reps (fun i => (X i).push _ (f.u i)) (f.send x) := by
  funext d
  change f.m (a.cells X d) = f.m (x.cell d)
  rw [e]

variable [Finite R]

lemma Best.patched {y : Label a.S s.A} {Y : ∀ i, Draft s (a.d i)}
    {m : a.Session} (h : a.Best m)
    (g : s.Sharp W) (hx : a.Track s x) (hy : a.Track s y) (k : a.Mixed x y)
    (ex : a.Reps X x) (ey : a.Reps Y y) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in late, (X i).Patched (Y i) ε := by
  refine eventually_all.mpr fun C => ?_
  obtain ⟨u,eq⟩ := h.patch g hx hy k C
  choose f e using fun d => ordinary.exists_rep (u d)
  have v : ordinary.see (fun i => (X i).patch (fun d => f d i)) = a.cells Y C := by
    unfold Draft.patch
    rw [Shard.see_iSup,ey,eq]
    refine iSup_congr fun d => ?_
    rw [Label.atom,← ex,← e]
    rfl
  exact ((Shard.eq_iff.mp v).eventually (gt_mem_nhds p)).mono fun _ he => ⟨_,he.le⟩

lemma Jam.patched (j : Jam a b c) (g : s.Sharp W)
    {Y : ∀ i, Draft s (b.d i)} (fx : ∀ i, (X i).Fits i) (fy : ∀ i, (Y i).Fits i)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in late, ((X i).push (c.d i) (j.z i).l).Patched ((Y i).push _ (j.z i).r) ε := by
  obtain ⟨x,hx,ex⟩ := a.decode X fx
  obtain ⟨y,hy,ey⟩ := b.decode Y fy
  exact j.best.patched g (j.l.receive hx) (j.r.receive hy) (j.mixed x y)
    (ex.send j.l) (ey.send j.r) p

end Tour

lemma Song.Sharp.patching [Finite R] {s : Song Q} (g : s.Sharp W)
    {ε : ℝ} (p : 0 < ε) :
    ∃ n, ∀ (D E J : W.Kiosk) (j : Combo D.toDesk E J) (x : Draft s D) (y : Draft s E),
      x.Fits n → y.Fits n → (x.push J j.l).Patched (y.push J j.r) ε := by
  by_contra! h
  choose D E J z X Y fx fy no using h
  let j : Tour.Jam ⟨D⟩ ⟨E⟩ ⟨J⟩ := ⟨z⟩
  obtain ⟨i,e⟩ := (j.patched g fx fy p).exists
  exact no i e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
