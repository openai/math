module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Gates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules

/-! Transport of graph ideals. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function Scores Game
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {D : W.Denoms} (r : D.Rig) {c : Context G.Z}
  {a b U : Pattern G.Z}

namespace Rig

variable {p : Setoid (Fin 2)} {F : Pattern G.Z}

theorem embed_move (s) : r.s.Embeds r.s 1 (r.m.move s) :=
  ⟨r.s.pres_move _, map_sub _⟩

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]
  [D.Workshop] [Pattern.CylRules G.K] {p' : Setoid (Fin 2)}

theorem graphMap
    {f : (r.pairStage p).Chart →ₐ[k] (r.pairStage p').Chart}
    {t : Pattern G.Z → Pattern G.Z}
    (s : r.P.Move) (φ ψ : G.Z → G.Z → G.Z)
    (eq : ∀ d, r.g.op₂ (f d) = (fun x y => r.m.move s (r.g.op₂ d (φ x y) (ψ x y))))
    (cut : ∀ {F}, F.IsCutoff → (t F).IsCutoff)
    (env : ∀ {a F}, a.Envelope F → (t a).Envelope (t F))
    (lift : ∀ {a F}, (t a).Envelope F → ∃ U, a.Envelope U ∧ t U = F)
    (tests : ∀ {a g},
      G.Tests r.s.nu (t a) (fun x y => g (φ x y) (ψ x y)) ↔ G.Tests r.s.nu a g)
    (den : ∀ {a g}, r.g.Denom a g →
      r.g.Denom (t a) (fun x y => g (φ x y) (ψ x y))) :
    r.g.GraphMap f t := by
  have test {a d} : G.Tests r.s.nu (t a) (r.g.op₂ (f d)) ↔ G.Tests r.s.nu a (r.g.op₂ d) := by
    rw [eq]
    exact ((r.embed_move s).tests (fun x y => (r.op_strict d (φ x y) (ψ x y)).rat)).trans tests
  have comap a : (r.g.graphIdeal p' (t a)).comap f = r.g.graphIdeal p a := by
    ext d
    rw [Ideal.mem_comap, r.mem, r.mem]
    constructor
    · rintro ⟨F, h, k⟩
      obtain ⟨_, e, rfl⟩ := lift h
      exact ⟨_, e, test.mp k⟩
    · rintro ⟨_, h, k⟩
      exact ⟨_, env h, test.mpr k⟩
  have gate {a b d} (h : r.g.Gate a b d) : r.g.Gate (t a) (t b) (f d) := by
    refine ⟨cut h.inner, env h.outer, test.mpr h.tests, ?_⟩
    rw [eq]
    exact r.denom_move (den h.denom) _
  refine ⟨comap, gate, fun a => le_antisymm (Ideal.map_le_iff_le_comap.mpr (comap a).ge) ?_⟩
  intro x hx
  obtain ⟨F, h, k⟩ := r.envelope hx
  obtain ⟨_, e, rfl⟩ := lift h
  obtain ⟨_, d, l⟩ := e.exists_between
  obtain ⟨g, z⟩ := r.exists_gate p d.cutoff l
  obtain ⟨y, rfl⟩ := r.dvd (gate z) x k
  exact Ideal.mul_mem_right y _ (Ideal.mem_map_of_mem f (r.mem.mpr ⟨_, d, z.tests⟩))

theorem graphMap_move
    {f : (r.pairStage p).Chart →ₐ[k] (r.pairStage p').Chart}
    (s) (eq : ∀ d, r.g.op₂ (f d) = (fun x y => r.m.move s (r.g.op₂ d x y))) :
    r.g.GraphMap f id :=
  r.graphMap s (fun x _ => x) (fun _ y => y) eq
    (fun h => h) (fun h => h) (fun h => ⟨_, h, rfl⟩) .rfl (fun h => h)

theorem row (v : (r.pairStage p).Rows) :
    r.g.GraphMap ((r.pairStage p).rowMap v) id :=
  r.graphMap_move ((r.pairStage p).rowMove v) (fun _ => rfl)

variable {u : two G.Z p' ⟶ two G.Z p}

omit [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]
  [D.Workshop] [Pattern.CylRules G.K] in
theorem op₂_map {φ ψ : G.Z → G.Z → G.Z}
    (h : ∀ x y : G.Z, u.act ![x, y] = ![φ x y, ψ x y]) (l : r.g.Plan u) (d) :
    r.g.op₂ (r.g.map l d) = (fun x y =>
      r.m.move ((r.g.subst u).wireMove l) (r.g.op₂ d (φ x y) (ψ x y))) := by
  funext x y
  unfold op₂ read₂
  rw [r.g.read_map, h]

theorem keep (h : ∀ x y : G.Z, u.act ![x, y] = ![x, y]) (l : r.g.Plan u) :
    r.g.GraphMap (r.g.map l) id :=
  r.graphMap_move _ (r.op₂_map h l)

theorem shift (v w : G.Z) (h : ∀ x y : G.Z, u.act ![x, y] = ![v * x, w * y]) (l : r.g.Plan u) :
    r.g.GraphMap (r.g.map l) (fun a => a.shift v w) := by
  refine r.graphMap _ _ _ (r.op₂_map h l) (fun k => k.shift _ _) (fun k => k.shift _ _)
    ?_ ?_ (fun k => r.denom_shift k v w)
  · exact fun {a F} k => ⟨F.shift v⁻¹ w⁻¹, by simpa using k.shift v⁻¹ w⁻¹,
      by simp [← Pattern.shift_mul]⟩
  · intro a g
    exact ⟨fun k => by simpa using k.shift v⁻¹ w⁻¹, fun k => k.shift v w⟩

theorem flip (h : ∀ x y : G.Z, u.act ![x, y] = ![y, x]) (l : r.g.Plan u) :
    r.g.GraphMap (r.g.map l) Pattern.flip := by
  refine r.graphMap _ _ _ (r.op₂_map h l) (fun k => k.flip) (fun k => k.flip)
    ?_ ?_ (fun k => r.denom_flip k)
  · exact fun {a F} k => ⟨F.flip, by simpa using k.flip, F.flip_flip⟩
  · intro a g
    exact ⟨fun k => by simpa using k.flip, fun k => k.flip⟩

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
