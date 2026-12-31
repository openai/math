module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.PanoramaAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DeskLaw
import OAI.NumberTheory.Langlands.PortraitSpend

/-!
# Residue wealth from mesh arrays

Fix a pane and a vocalist for it. The lower panorama bound on this pane
translates into

* gains on the desk at our chosen mount; and
* in the case of zero switches, a window rank bound at the origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open CategoryTheory.Langlands
open scoped Ac
open Mesh ArchGrid

variable [GenericKit.{0}] [VelocityKit.{0}] [ResidueKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} (f : Fleet R p)
  {F : Type} [Field F] [NumberField F]
  (S : FieldSetup F) (x : Chip)
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

structure Flood (I : Type) [Fintype I] [DecidableEq I] (m : Micro)
    (ℓ μ δ a B : ℝ) (q : Vocalist R p C) : Prop where
  pane : Pane I (f.gears S.chassis) x (S.chartAt x.style) S.chart m ℓ μ δ
  small : δ ≤ 1
  valid : q.Valid
  air : q.vox.OnAir S.chassis x m
  arch : f.ArchEst S x m ℓ B q.vox
  pano : PanoramaBound I S.chassis.g δ μ a B m

variable {f S x} {q : Vocalist R p C} {m : Micro} {ℓ μ δ a B : ℝ}

section
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem wealth [Subsingleton (Eval C)] (h : f.Flood S x I m ℓ μ δ a B q)
    {n : I → ℕ} (W : Switch S.chassis R q.geo m n) (hn : ∀ k, n k ≤ m.M ^ 3)
    (hw : W.Good) :
    ∃ b, W.Mount x b ∧
      ∀ {A : FB C} (d : Portrait (q.vocal.draw b) A) {s}, |s| ≤ B →
        ∀ T : ListIdx (f.gears S.chassis) x m ℓ μ × Index n → S.chassis.Songs p m none,
        RealArray S x ℓ B (fun i => sample (f.gears S.chassis) x m ℓ μ (S.chartAt x.style) S.chart i.1) T →
        (∀ i, (T i).Clear) →
        (∀ i, W.Fit x a i.2 (q.vox.vibe (T i))) →
        (1 - δ)^2 * factor (f.gears S.chassis) x m ℓ * oscFactor μ n * m.leafTail s ≤
          rk (⨆ i, d.face (q.vox.leaf x (T i) s)) := by
  obtain ⟨b,hb,e⟩ := hw.mount x
  obtain ⟨L,good,split,track⟩ := h.pane.strip n
  refine ⟨b,hb,?_⟩
  intro A d s hs T hp hc fit
  have sharp (i j) (e : L.tile i = L.tile j) :
      Sharp x (L.z i) (L.z j) (q.vox.vibe (T i)) (q.vox.vibe (T j)) := by
    obtain ⟨a,⟨hi,hzi⟩,hj,hzj⟩ := split.syncTile i j e
    rw [← hzi,← hzj]
    exact h.arch.sharp hp i j a hi hj
  let z := fun i : ListIdx (f.gears S.chassis) x m ℓ μ × Index n =>
    coord (f.gears S.chassis) x m S.chart
      (sample (f.gears S.chassis) x m ℓ μ (S.chartAt x.style) S.chart i.1)
  obtain ⟨P,hP⟩ := hw.panorama (a := a) x (fun i => q.vox.vibe (T i))
    (fun i j => h.air.caliber (hc i) (hc j)) L good z split.apart sharp
    (h.arch.separates hp)
    (fun i => by rw [track]; exact fit i) e
  have et i := q.vox.leaf_eq x (h.air.taut (hc i)) s
  simp_rw [et]
  apply le_trans _ (h.pano h.valid good hP (h.pane.card n hn) d hs)
  have hs' := sub_nonneg.mpr h.small
  rw [mul_assoc ((1 - δ) * m.leafTail s)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.pane.lower n) (by positivity))
  apply le_of_eq; ring

theorem Flood.flash (h : f.Flood S x I m ℓ μ δ a B q) (desk : DeskReady m)
    {ε} (he : 1 - ε ≤ (1 - δ)^2) :
    f.Flash S x I m ℓ ε μ a B q.vox := by
  have := h.valid.scalar
  intro n W hn hw
  obtain ⟨b,hb,pay⟩ := wealth h W hn hw
  obtain ⟨A,⟨d⟩⟩ := Portrait.exists_iff.mpr (h.valid.realized b)
  refine ⟨b,hb,?_⟩
  intro s hs u H sale r
  obtain ⟨k,g⟩ := (desk h.valid).1 sale r d
  refine ⟨k,fun T hp hc fit => g T ?_⟩
  simp only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true]
  apply le_trans _ (pay d hs T hp hc fit)
  have fpos := factor_pos (f.gears S.chassis) x m h.pane.side.pos
  have op : 0 ≤ oscFactor μ n := by unfold oscFactor; positivity
  gcongr

end

theorem Flood.scanner {I : Type} [Fintype I] [DecidableEq I] [IsEmpty I]
    (h : f.Flood S x I m ℓ μ δ a B q)
    (T : ListIdx (f.gears S.chassis) x m ℓ μ → S.chassis.Songs p m none)
    (hp : RealArray S x ℓ B (sample (f.gears S.chassis) x m ℓ μ (S.chartAt x.style) S.chart) T)
    (hc : ∀ i, (T i).Clear)
    {s H : ℝ} (hs : |s| ≤ B) (hH : 0 < H) :
    (1 - δ)^2 * factor (f.gears S.chassis) x m ℓ * m.leafTail s * H ≤
      rk (⨆ i, genRed H (q.vox.leaf x (T i) s)) := by
  have := h.valid.scalar
  let n : I → ℕ := isEmptyElim
  let W : Switch S.chassis R q.geo m n :=
    ⟨⟨isEmptyElim,fun {i} => isEmptyElim i⟩,fun i => isEmptyElim i⟩
  obtain ⟨b,hb,pay⟩ := wealth h W (fun i => isEmptyElim i) ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  obtain rfl : b = 0 := by simpa using hb.norm
  let A := S.chassis.leafLab R x m none
  let d : Portrait (q.vocal.draw (A := A) 0) (q.rep.wire A) :=
    ⟨IsoA.refl _, by rw [h.valid.vocal.cold]; rfl⟩
  have lower := pay d hs (fun i => T i.1)
    ⟨fun i => hp.mem _, fun i => hp.input _, fun i => hp.det _, fun i j => hp.see _ _⟩
    (fun i => hc _) (fun _ => ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩)
  rw [show oscFactor μ n = 1 from by simp [oscFactor],mul_one] at lower
  have pay := d.spend (aid _) Finset.univ (fun i => q.vox.leaf x (T i) s) (le_refl H)
  have e : d.iso.inv = aid _ := rfl
  simp [Finset.sup_eq_iSup,e] at pay
  rw [mul_comm _ H]
  apply le_trans _ pay
  apply mul_le_mul_of_nonneg_left _ hH.le
  exact lower.trans (rk_mono (iSup_le fun i => le_iSup_of_le i.1 le_rfl))

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
