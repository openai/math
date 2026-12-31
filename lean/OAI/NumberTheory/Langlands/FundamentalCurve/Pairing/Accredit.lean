module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Service
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitGates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings.Matches.MatchesGates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Recovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GameWorks

/-! # A packing seed approved by the unary markings allows recovery -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {K : Kit k}

omit [Points k] in
abbrev unaryTest (K : Kit k) (x : D.Obj (Opposite.op K.unaryChart)) : D.Test := ⟨_,x⟩

variable {x : D.Obj (Opposite.op K.unaryChart)}
variable {L : Orders D P} {M : Markings D} {o : K.G.Retained}

theorem Metering.Valid.authorize [HaveComponent k]
    {m : Metering K} (v : m.Valid)
    (hs : (m.marking (K.ord 1)).Settled)
    (g : (L.setup M.approvals).Good)
    (vis : ∀ t, L.Visible (unaryTest K x) (K.g.read 1) t)
    (row : ∀ p, ∃ f : unaryTest K x ⟶ unaryTest K x, (baseMap f).unop = K.unaryRow p)
    {C : K.unaryStage.ClockSeed}
    (pack : K.g.Packs K.s C)
    (gates : K.unaryStage.OrbitGates 1 K.s o C.clock.r)
    (hm : M.Matches (unaryTest K x) C.clock.r)
    (ok : C.clock.component ∈ M.approvals.approved (unaryTest K x)) :
    Authorized m ((L.setup M.approvals).dec (unaryTest K x)) := by
  let Y := unaryTest K x
  let d : Deco K.unaryChart := (L.setup M.approvals).dec Y
  have trusted (c : Clock K.unaryChart) (hc : C.clock.Path c) : d.Trusted c.mask :=
    (L.setup_trusted _ _ _).mpr ⟨c,rfl,(hc.component (R := Y.base.unop)) ▸ ok⟩
  have no : ¬ d.unitBills := id
  have := v.play
  have : L.Law := g.law
  refine ⟨⟨no, C, pack, trusted _ .refl⟩, hs d no ?_⟩
  exact {
    backward p := by
      obtain ⟨f,hf⟩ := row p
      have he := g.exact f
      rw [hf] at he
      exact he
    clocks := by
      refine ⟨_, Or.inl (L.setup_approvedBy _ Y), ?_⟩
      rintro _ ⟨r,rfl⟩ i
      obtain ⟨p,hp⟩ := o.nonempty i
      exact ⟨C.clock.r i,p,(r.compatible _ _).trans (hm i).ge,
        (gates.pass i).lt hp,
        fun _ _ hy => ((v.op.covariant hy).strict 1).strictAt _⟩
    pack I := by
      obtain ⟨c,hc,-,fresh⟩ := (pack.works v.op).fresh I
      exact ⟨_, trusted c hc, fun a w c ha _ => fresh a w c ha⟩
    denom y hy := by
      obtain ⟨t,ht⟩ := (show L.Denom Y y from hy).exists_support
      exact (vis t).unit ht
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
