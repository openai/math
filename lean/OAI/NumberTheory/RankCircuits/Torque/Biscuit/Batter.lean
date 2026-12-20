/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Badge

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Tin
public import OAI.NumberTheory.RankCircuits.NSA.Whisk

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


open scoped Whisk
open Filter

variable [PlaceAPI] {z : Archive} {F : Cab z}

@[trop_unfold] def Batch (u : ℝˢ) (s : Slot) :=
  (s.a ≼ₐ[u] 1) ∧ (1 ≼ₐ[u] s.a) ∧ (s.t ≼ₐ[u] 1) ∧ (1 ≼ₐ[u] s.t) ∧ (1 ≼ₐ[u] s.ell)

def Butter (F : Cab z) {m : ℕˢ} (s : Slot) (D : Rotor z.Spect m)
    (x w : Paint z.Spect) :=
  D.Valid s.t ∧ (m : ℝˢ) ≤ pencilWidth ∧
  OnTin F D.k ∧ (∀ i, |(D.k i : ℝˢ)/shearBase| ≤ 1) ∧
  OnTin F x ∧ (∀ i, |x i| ≤ 1) ∧
  OnTin F w ∧ hpFree D.strip w ∧
  (∀ i, |(D.k i : ℝˢ)/shearBase + x i - w i| ≤ (Q 0)⁻¹)

@[legal] lemma legal_butter (F : Cab z) : Legal (@Butter _ z F) := by
  unfold Butter; legal

variable {s : Slot}

section
omit [PlaceAPI]

lemma Batch.good (b : Batch 2 s) : s.Good gS := by xtrop

private lemma strips : ∃ n : ℕˢ, (1 ≺ (n : ℝˢ)) ∧ (n : ℝˢ)^10 ≼ packetLog :=
  ⟨Qbits 30, by trop⟩

private lemma narrow (b : Batch 2 s) {n : ℕˢ} (p : 1 ≺ (n : ℝˢ))
    (q : (n : ℝˢ)^10 ≼ packetLog) (i : HFin n) :
    Ready (s.sector i) := by
  trop only [b,p,q,s.sector_t i,s.sector_ell i,s.sector_posn i]
end

private lemma lip {m : ℕˢ} {D : Rotor z.Spect m} {x w}
    (h : Butter F s D x w) (b : Batch 2 s)
    (l : hexp D.w ≼ 1)
    {v : Slot} (r : Ready v) (a : v.a ≼ 1 ∧ 1 ≼ v.a) (e : v.t = s.t) :
    Rated z v D ∧ Rig F v D.k ∧ Breeze F v x ∧ Agree v D.k x w := by
  rcases h with ⟨d,u,k,small,t,y,_,_,err⟩
  have j : Rig F v D.k := ⟨r.good,fun i => by unfold phase; xtrop only [a,small i],k.wing⟩
  refine ⟨?_, j, ⟨r.good,fun i => by xtrop only [a,y i],t.wing⟩, fun i => by xtrop only [a,err i]⟩
  have m₁ : Vol m := by xtrop only [u]
  refine ⟨r,by rwa [e],⟨m₁,by xtrop only [l],j.load⟩,?_,?_⟩
  · xtrop only [d.slope,b,a,d.a_pos,d.a]
  unfold Rotor.bill; trop only [u,l,a,d.one,show D.w ≤ hexp D.w by standardize; exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)]

variable [Keeps z]

def Discrepancy (F : Cab z) (p q : HParam) (u : ℝˢ) :=
  ∀ (s : Slot) (m : ℕˢ) (D : Rotor z.Spect m), Batch u s → (hexp D.w ≼ₐ[u] 1) →
  ∀ x w, Butter F s D x w → ∀ o, hpFree D.strip o → ∀ f, Glaze z D o f → ∀ c,
    (scraps F p q s D o x f c).val ≺ₐ[u] 1

private lemma raw (pas : F.PAS) (port : F.PortEnd) {p q} (h : NS p) (k : NS q) :
    Discrepancy F p q 2 := by
  obtain ⟨n,r,d⟩ := strips
  have : Nonempty (HFin n) := by
    have : 0 < (n : ℝˢ) := by xtrop
    standardize with this
    exact ⟨⟨0,by exact_mod_cast this⟩⟩
  intro s m D b a x w j o base f g c
  suffices scraps F p q s D o x f c ≺ 1 by xrtrop -triggers only [this]
  have batch : Batch 2 s := b
  have A := g.shell F h D.k x c
  have B := tack_shell F k D.k x
  have T := Silhouette.gate j.1 F.torch
  have U := Silhouette.sorted j.1 o
  have ss : ∀ i : HFin n, scraps F p q (s.sector i) D o x f c ≺ 1 := by
    intro i
    obtain ⟨r',k',x',e⟩ := lip j b a (narrow b r d i) (by xtrop only [batch,s.sector_posn i]) (s.sector_t i)
    rcases j with ⟨_,_,_,_,t,_,tw,u,_⟩
    exact scarce pas port r' k' x' t tw u e h k base g c
  have zzz := Silhouette.pooled (Batch.good b) (show gS.Mod n by xtrop only [d]) A B T U ss
  exact zzz

lemma crisp (pas : F.PAS) (port : F.PortEnd) {p q} (h : NS p) (k : NS q) :
    ∀ᶠ u in Swell, Discrepancy F p q u := by
  have l : ⊥ < z.main.G := by xtrop
  suffices ∀ᶠ u in Swell,
      ∀ (m : ℕˢ) (D : Rotor z.Spect m) s x w o f c,
      Batch u s → (hexp D.w ≼ₐ[u] 1) →
      Butter F s D x w → hpFree D.strip o → Glaze z D o f →
      (scraps F p q s D o x f c).val ≺ₐ[u] 1 from
    this.mono (fun _ v s m D b a x w j o base f g c =>
      v m D s x w o f c b a j base g)
  apply swDeck
  iterate 6 apply swPair
  apply swIntro
  intro f
  unfold Batch
  whisk
  exact fun i b a j base g => raw pas port h k _ _ _ b a _ _ j _ base _ g _
