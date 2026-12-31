module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Blaze.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Glints.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.PriceLaw

/-! # Terms for selling with minted coins -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open FieldSetup Wall Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  {x : h.Blaze}

open Rates EN

structure OnCue (l : S.Scope p) (f : Fleet R p) (s : ℝ) : Prop where
  heat : f.HeatWeek S.chassis s
  mime {G : Geo K} {Q : Choir R G p} : Q.Valid →
    ∀ {q : Setup R f.tuner S.chassis s}, q.Fits → q.MimeLaw Q
  motion : l.Kinematics
  glasses : l.Detection

namespace Sale

open Hall.Blaze Engine Garland
variable {v : PieSeason}

lemma bright (cue : OnCue l f v.s) (d : x.Dock) {i}
    (gl : h.r.Glints h.A i v.ε)
    {y} (hy : h.r.Voiced h.A u.vox i y)
    {w : l.Window} (off : w.1 = 1)
    (j : Rig S.clock (bin d i) Empty) (t) :
    Lit (fashion x y w) v t (sign d i) j (j.hire.film (tune d y)) := by
  intro slot
  let a := j.hire.leaf slot
  have e : a.1.val = d.val := Finset.mem_singleton.mp a.1.prop
  have side : (x.G.side d).val = h.r.s0.side a.1.val.col := by rw [e]; rfl
  have color : x.G.color d = h.r.s0.color a.1.val.col := by rw [e]; rfl
  exact gl.row cue.motion cue.glasses hy.inside off h.j h.mem _ _
    _ (e ▸ x.mem d) (by rw [e]; exact (x.here d).symm) side color _ a.2 ..


lemma terms (cue : OnCue l f v.s)
    {r : Sale x} {F₀ : S.Metar} {c : ℝ} {k : r.a.knot}
    (cash : r.θ*c ∈ Set.Ioc (0:ℝ) v.u0)
    (shy : (r.θ*c)/cap v.s ≤ r.H)
    {d : x.Dock} {i}
    (gl : h.r.Glints h.A i v.ε)
    {j : Rig S.clock (bin d i) Empty}
    (lease : Lease l r.chart r.D r.K₀ F₀ v (sign d i) (r.orders k d) 0 j) :
    Terms (fun y : h.pose i => (bin d i).ticket (u.vox i) r.H (tune d y))
      (u.v.width i) r.H (bin d i).target ((bin d i).toll (r.θ*c + r.H))
      (fun y => r.Coin F₀ v c k d ⟨i,y⟩) := by
  obtain ⟨P,W,fit,on⟩ := lease.plan _ cash
  intro s lo hi coin
  rw [u.width]
  simp only [one_mul]
  let q := j.setup R f.tuner S.chassis v.s
  have hq : q.Fits := lease.layout.fits ..
  have plays (y : s) : q.Testable (u.vox i) (tune d y) ∧
      q.Rehearses (u.vox i).choir (r.θ*c) r.H P W (j.hire.film (tune d y)) (lo y) (hi y) := by
    obtain ⟨hy,w,off,mild,claim⟩ := coin y
    have helps := (on _ mild _ (bright cue d gl hy off j _)).1

    exact ⟨⟨hy.studio (booth_sub d) (uniform d i), helps.reasonable⟩,
      helps.rehearses _ _ claim (cue.mime (u.member i).choir hq)⟩
  exact cue.heat.price (u.has i) hq cash.1 shy fit
    (x := fun y : s => tune d y) (fun y => (plays y).1) (fun y => (plays y).2)

end Sale
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
