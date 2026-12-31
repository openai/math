module

public import OAI.NumberTheory.Langlands.LatticeModifications.Detect
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Sparse detection

Packets detect if they include at least one packet of rank one per
label on a rational interior ray. We can move sight to a different
such packet; this allows using a sharp grid through pencil packets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG Probe Oriel Pair Illum Lab

variable {ι : Type} {S : Test ι}

/-- Has a packet of rank one for every label on some interior ray. -/
def RichSet (T : Set S.Packet) : Prop :=
  ∃ a v : ι → ℚ, (∀ i, 0 < v i) ∧
    ∀ q : ℚ, 0 ≤ q → ∃ x ∈ T, S.label x = a + q • v ∧ S.rank x = 1

namespace Watch

variable [Fintype ι]
  {d : ι → ℕ} {M : Metal} {G : Graph} {R : Roll G S.Packet M.C.Obj}

section

variable {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
  {w : Watch d M R p g}

/-- Can move to packets of same label and rank. -/
lemma Detects.of_suffices {A T} (h : w.Detects A) (r : S.Ranked)
    (m : ∀ x ∈ A, ∃ y ∈ T, S.label y = S.label x ∧ S.rank y = S.rank x) :
    w.Detects T := by
  intro X Y Z f k t
  refine h fun x hx => ?_
  obtain ⟨y,hy,l,p⟩ := m x hx
  obtain ⟨d,s⟩ := t y hy
  obtain ⟨e⟩ := r.iso l p
  let i : w.seen y ≅ w.seen x := Functor.isoWhiskerLeft
    (w.view.h ⋙ underlying _ _) ((evaluation ..).mapIso e)
  exact ⟨d.of_iso (i.app _) (i.app _) (i.hom.naturality _),
    (Same.of_iso _ _ i _).symm.trans
      ((s.post _).trans (Same.of_iso _ _ i _))⟩

end

private lemma sharp (n : ℕ) (K : ℝ) (h : 0 < K) (b : ℕ → Budget) :
    ∃ (p : Plate n 0) (z : ℂ), p.budget = b p.top ∧ 0 < z.im ∧
      SharpGrid K 0 p.step p.top z := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (K * K))
  refine ⟨⟨1, by norm_num, m + n, Nat.le_add_left .., b _⟩,
    ⟨-(K * K), K⟩, rfl, h, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact one_pos
  · simp
  · simp only [Rat.cast_zero, Nat.cast_add, Rat.cast_one, mul_one]; linarith
  · simp

variable {V : Venue (orthant ι)} {g : G.Rep V.C.Obj} {k : ℕ}
  (w : Watch d M R V.P.price g) [CanvasLaw] [Test.RFLaw]

lemma detects_rich (facets : ∀ n, ∃ K b, Facets n K b) (h : M.Good)
    (f : Fuel d S) (t : V.P.Bench k) {T} (r : RichSet T) : w.Detects T := by
  obtain ⟨a,v,hv,m⟩ := r
  let s : Stencil Unit ι := ⟨a,fun _ => v⟩
  have pos : (orthant ι).Pos (qr v) := by
    intro i; change 0 < (v i : ℝ); exact_mod_cast hv i
  obtain ⟨_,wide⟩ := f.rich
  have hex : ∃ n, Nonempty (S.Pencil (one n) s) := by
    obtain ⟨d,_,p⟩ := wide.pencil s fun _ => by rw [f.cone]; exact pos
    exact ⟨d (),p⟩
  obtain ⟨n,⟨P⟩⟩ := hex
  obtain ⟨K,b,F⟩ := facets n
  obtain ⟨p,z,e,hz,c⟩ := sharp n K F.pos b
  have inside : s.route (pt z) ∈ (orthant ι).tube := by
    have hemi : im (pt z) = z.im • Euler.axis () := by
      ext ⟨⟩
      change z.im = z.im * _
      simp [Euler.axis]
    rw [mem_tube, s.im_route, hemi, map_smul, rx_axis, s.mat_axis]
    exact (orthant ι).smul hz pos
  have onGrid : w.Detects (Set.range fun i => P.f.obj (ln n (p.grade i))) :=
    w.detects P h f t F e c ⟨inside,rfl⟩ (tube_subset_ctube _ inside)
      (fun i => ⟨i,rfl⟩)
  apply onGrid.of_suffices wide.toRanked
  rintro _ ⟨i,rfl⟩
  rw [P.label,P.rank,Stencil.label,
    show pt (p.grade i) = p.grade i • Euler.axis () from by
      ext ⟨⟩; change p.grade i = p.grade i * _; simp [Euler.axis],
    map_smul,s.mat_axis]
  exact m _ (p.grade_nonneg i)

end Watch
end OAI.NumberTheory.Langlands.LatticeModifications.Licence
