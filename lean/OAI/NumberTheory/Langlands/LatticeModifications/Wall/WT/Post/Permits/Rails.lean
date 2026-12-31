module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Load

/-!
# Vouchers passing on a permitted route
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Filter Ordnance Setting Lab Plaques
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} [Finite σ] [Finite τ] {X Y : Node R.k}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

variable {P : Post A σ α X} {Q : Post B τ β Y}
    {f : Chord A σ B τ}
    {t : A.D.Dye α → B.D.Dye β → Prop} {p : Y.Roof X}
    {j : ℕ} {ξ : X.E} {η : Y.E}

lemma Permits.ships_of_carry {b} (h : P.Permits Q f t p) (v : Q.Valid b)
    (carry : ∀ (i k) (m : (P.q i).Map (Q.q k)) (g : m.Good),
      (P.win i).Square (Q.win k) p m →
      (P.q i).Healthy →
      ∀ s, (P.win i).Voucher s j ξ →
        (Q.win k).Voucher ((g.deskHom (v.healthy k)).script s) j η) :
    P.Ships Q j ξ η f t := by
  intro x y ox oy e i r
  refine ⟨oy,?_⟩
  filter_upwards [h i] with k
  rintro ⟨m,base,good,lit,sq,hears,books⟩
  refine ⟨⟨v.healthy k,_,carry i k m good sq r.healthy _ r.voucher⟩,?_⟩
  have hx : f.Reserved (P.book i x) (Q.book k y) m :=
    ⟨.of_tunnel sq.choose_spec.1, fun h => books h ox oy e⟩
  exact ⟨⟨m,base,good,lit,fun g => hears ox oy e g⟩,hx,rfl⟩

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
