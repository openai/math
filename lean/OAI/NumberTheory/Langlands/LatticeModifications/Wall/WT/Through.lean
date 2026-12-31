module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Permits.Rails
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Mint Lamp Ordnance Filter Setting Lab Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ α β : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {D : Dial S τ}
  {a b : ℕ} {q r : Eon} {i : R.I} {j : ℕ}


lemma takes_itself (d : Dial S σ) : d.Includes d LinearMap.id where
  nonneg h := by rwa [Edition.rx_id, LinearMap.id_apply]
  lit _ h := by rwa [Edition.rx_id, LinearMap.id_apply]
  equals x := by rw [Edition.rx_id, LinearMap.id_apply]

lemma keystone_anti (R : Roster) : Antitone R.keystone :=
  fun _ _ h _ hu i hi => J.congruence_anti h (hu i hi)

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]

lemma Post.Permits.ships {T : Shape R} {B : Ordnance T}
    {X Y : Node R.k}
    {P : Post A σ α X} {Q : Post B τ β Y}
    {f t} {p : Y.Roof X} (h : P.Permits Q f t p)
    {c} (v : Q.Valid c) {ξ : X.E} {η}
    (pull : p.pull ξ = η) : P.Ships Q j ξ η f t := by
  subst η
  exact h.ships_of_carry v (fun _ _ _ g sq w _ e =>
    e.carry sq g w (v.healthy _))

variable [ReelBase R] [Subsingleton R.I] [HomeAPI R]
  [Finite α] [Finite β]

lemma down_ships
    (A0 : A.Body) (d0 : d.Valid) (D0 : D.Valid)
    {f} (inc : d.Includes D f)
    {h : q.Valid S a} {k : r.Valid S a} (le : A.floor ≤ r.l)
    (qr : q ≤ r)
    {ξ : (h.node i α).E} {η}
    (e : (h.step k qr i α).pull ξ = η) :
    (homePost A d h i α).Ships (homePost A D k i α)
      j ξ η (.plain A f)
      (fun x y => y.Reads 1 0 some x (R.keystone q.t)) := by
  have p := HomeAPI.straight A0 d0 (chamber_into A inc) (GlowAPI.down h k qr i α)
    (h.down_band k qr i α).subset
  rw [Pi.one_apply, R.pitch_one] at p
  apply p.ships (HomeAPI.post A0 D0 k le i α)
  rw [Node.Map.pull_roof]
  exact e

lemma fold_ships
    (A0 : A.Body) (d0 : d.Valid)
    {h : q.Valid S a} (le : A.floor ≤ q.l)
    (ξ : (h.node i α).E) (c : β → Option α) :
    (homePost A d h i α).Ships (homePost A d h i β)
      j ξ ((h.recolor i c).pull ξ) (.refl ..)
      (fun x y => y.Reads 1 0 c x (R.keystone q.t)) := by
  have ee : h.Echoes h i 1 c (h.fold i c) :=
    fun _ _ ha p x _ => h.link_fold i c ha p x
  have p := HomeAPI.straight A0 d0 (chamber_into A (takes_itself d)) ee (h.fold_band i c)
  rw [Pi.one_apply, R.pitch_one] at p
  exact p.ships (HomeAPI.post A0 d0 h le i β) (Node.Map.pull_roof _ _)

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
