module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Bright
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Ships.Dock

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Mint Lamp Ordnance Filter Setting Lab Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ α β : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {D : Dial S τ}
  {a b : ℕ} {q r : Eon} {i : R.I} {j : ℕ}


open scoped _root_.Topology in
lemma change_keys [R.Valid] (g : R.J) (t : ℕ) :
    ∃ n : ℕ, ∀ m ≥ n,
      oldLevel (R.wtDiag g) (R.keystone m) ≤ R.keystone t := by
  let f : R.J → R.J := fun x => g⁻¹*x*g
  have h : Tendsto f (𝓝 1) (𝓝 1) := by
    have c : Continuous f := (continuous_const.mul continuous_id').mul continuous_const
    simpa [f] using c.tendsto 1
  obtain ⟨n,-,le⟩ := (J.hasBasis_congruence R.p R.k R.n R.σ).mem_iff.mp
    (h (J.isCO_congruence _ _ _ _ t).mem_nhds)
  refine ⟨n,fun m mn x hx i hi => ?_⟩
  have k : g * x i * g⁻¹ ∈ J.congruence _ _ _ _ n := J.congruence_anti mn (hx i hi)
  have p : f _ ∈ J.congruence _ _ _ _ t := le k
  simpa [f, mul_assoc] using p

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]
variable [ReelBase R] [Subsingleton R.I] [HomeAPI R]
  [Finite α] [Finite β]
variable [ReelLegend R] [ReelLegible R]


lemma step_ferries
    (A0 : A.Body) (d0 : d.Valid) (D0 : D.Valid)
    {f} (inc : d.Includes D f)
    (h : q.Valid S a) (le : A.floor ≤ q.l)
    (k : r.Valid S a) (qr : q ≤ r)
    (e) (x : S.Scroll i a) :
    (homePost A d h i Unit).Ferries (homePost A D k i Unit)
      j (h.legend i e x) (k.legend i e x) (.plain A f) id 0 :=
  Post.Ships.regular A (down_ships A0 d0 D0 inc (le.trans qr.3) qr
    (h.legend_step k qr i e x)) (HomeAPI.post A0 d0 h le i _)
    (HomeAPI.post A0 D0 k (le.trans qr.3) i _) (keystone_anti R qr.1)

lemma charge_imports
    (a0 : A.WTReady) (d0 : d.Valid) (D0 : D.Valid)
    {f} (inc : d.Includes D f)
    {x : S.Scroll i a} {e w}
    (v : (charged R).sign A d i j e x w) :
    ∀ᶠ r : Years S a A.floor in atTop,
      (homePost A D r.2.1 i Unit).Imports j (r.2.1.legend i e x) (.plain A f) id 0 w := by
  obtain ⟨⟨q,h,le⟩,_,s,rfl⟩ := v
  filter_upwards [Years.eventually_ge q] with r qr
  exact (step_ferries a0.body d0 D0 inc h le r.2.1 qr e x).imports s

lemma charge_shift [R.Valid]
    (a0 : A.WTReady) (d0 : d.Valid)
    (g : R.J) (hg : g.Allows a b)
    {x : S.Scroll i a} {e w}
    (v : (charged R).sign A d i j e x w) :
    ∀ᶠ r : Years S b A.floor in atTop,
      (homePost A d r.2.1 i Unit).Imports j
        (r.2.1.legend i e (x.post (bounded.translate _ hg) rfl)) (.refl A σ)
        (retreat (R.wtDiag g)) (R.pitch g) w := by
  obtain ⟨⟨q,h,le⟩,_,s,rfl⟩ := v
  obtain ⟨z,hw⟩ := eventually_atTop.mp (h.exists_letter i (R.wtDiag g) hg)
  obtain ⟨n,N⟩ := change_keys g q.t
  filter_upwards [Years.eventually_ge z, Years.eventually_large n] with r rz rn
  have k := r.2.1
  obtain ⟨l,eql⟩ := hw _ rz k
  have ec : h.Echoes k i (R.wtDiag g) some l.leg := fun _ _ => l.link
  have p := HomeAPI.straight a0.body d0 (chamber_into A (takes_itself d)) ec l.sub
  have sh := HomeAPI.post a0.body d0 h le i Unit
  have sk := HomeAPI.post a0.body d0 k r.2.2 i Unit
  have eq := (l.map.pull_roof _).trans (eql e x)
  exact (Post.Ships.shifted A (p.ships sk eq) sh sk (N _ rn.1)).imports s

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
