module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Canopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Openings.Filming
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Wider

/-! # Opening stock for standalone filming -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Wall Filter _root_.Topology

variable [Vent] [Roofs] [law : VentLaw] {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {g : Sovereign}

include law

theorem openings
    (pos : ∀ i, 0 < S.clock.dim i)
    (trace : ∀ (Ω : Mask S), 0 < (Offset.Haar S.n F S.b).real Ω →
      ∀ hΩ : Set.Nonempty (Ω : Set (Offset S.n F)), ∃ ν, (l.imprint hΩ).Average ν)
    (h : g.Reigns)
    (deals : ∀ {s : Spire l} {t : EaglePath s} {Ω : Mask S} {σ : Summit t Ω},
      g.accept σ → ∃ offers, σ.Deals offers) :
    Openings l := by
  intro s ok sane rat d rent Ω hp
  obtain ⟨t,v,rfl,height⟩ := access ok sane rat rent (g.min ·)
  have hΩ : Set.Nonempty (Ω : Set (Offset S.n F)) := by
    by_contra a
    rw [Set.not_nonempty_iff_eq_empty.mp a] at hp
    simp at hp
  obtain ⟨_,avg⟩ := trace _ hp hΩ
  obtain ⟨σ,accept⟩ := h.issue t hΩ avg v height pos
  have sound := h.sound accept
  obtain ⟨_,d⟩ := deals accept
  refine ⟨hΩ,t.air,v.air,fun z hz ε pe => ?_⟩
  obtain ⟨i,ev⟩ := d.openings sound hz pe
  have lim : Tendsto (fun n : ℕ => (n,z)) atTop (atTop ×ˢ 𝓝 z) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [lim.eventually ev] with _ stock
  have x := stock Ω
  have eq : σ.O.gross z = _ := sound.gross sound.average z
  rw [eq,mass,inf_idem,mul_comm] at x
  exact ⟨_,x⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
