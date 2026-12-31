module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.AG.GD.Reservation

/-! # Transporting certification along a roof -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint

open _root_.CategoryTheory AG Space

variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
  {σ τ : Type} [Finite σ] [Finite τ] {P : Counter S σ} {Q : Counter T τ}
  {X : Node G.k}

namespace Window

variable (w : Window X P) (r : Q.M.special.gd.Roof P.M.special.gd)

/-- Node on Q special with cap pulled from X (via P). -/
@[implicit_reducible] def far : Node G.k where
  space := Q.M.special.space
  gd := Q.M.special.gd
  cap := r.preimage w.view.cap
  closed := r.trace_closed w.view.stable w.view.closed
  stable := r.trace_stable w.view.stable

omit [Finite σ] [Finite τ] in
lemma far_cap :
    ptMap (r.tgt ≫ w.f) ⁻¹' X.cap = ptMap r.src ⁻¹' (w.far r).cap := by
  rw [show ptMap (r.tgt ≫ w.f) = ptMap w.f ∘ ptMap r.tgt from funext (ptMap_comp _ _)]
  exact (r.trace_src w.view.stable).symm

def farView : Window (w.far r) Q := ⟨𝟙 _,GD.refl _⟩

def farRoof (e : ZarSurj r.src) : (w.far r).Roof X :=
  ⟨_,_,e,r.tgt ≫ w.f,r.map.trans w.map,(w.far_cap r).le⟩


omit [Finite τ] in
lemma far_square {f : P.Map Q} (t : f.Tunnel r) :
    w.Square (w.farView r) (w.farRoof r t.zar) f :=
  ⟨r,t,𝟙 _,GD.refl _,⟨.ofEq rfl rfl⟩,⟨.ofEq rfl rfl⟩⟩

variable {w r}
  [ChowBM G.k] [Biv (Space G.k)] [ChowCharge G.k] [CarryAPI G]

lemma Voucher.further {s j α} (v : w.Voucher s j α) {f : P.Map Q}
    (t : f.Tunnel r) (g : f.Good) (p : P.Healthy) (q : Q.Healthy) :
    (w.farView r).Voucher ((g.deskHom q).script s) j ((w.farRoof r t.zar).pull α) :=
  v.carry (w.far_square r t) g p q

end Window
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
