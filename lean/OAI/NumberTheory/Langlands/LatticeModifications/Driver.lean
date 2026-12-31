module

public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskEntry
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rotate
import OAI.NumberTheory.Langlands.PNT.Element

/-!
# Split driver

Auxiliary donor: at an arbitrarily large split
prime for the splitter, we have a scope and its aliases; can transfer
the Style hypotheses to them.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p q : Nat.Primes}

/-- Get scopes conjugate (at the splitter) by any chosen σ. -/
private lemma rotate (l : S.Scope p) (split : l.theta = 1)
    (P : PlaceTower) (σ : Gal(S.E/ℚ)) :
    ∃ r : S.Scope p, r.theta = 1 ∧ r.v.val = σ • l.v.val ∧ r.τ = P.cast S.split r.v ∧
      ∀ x, r.τ (σ x) = l.τ x := by
  have eq := l.v.val.restrict_smul σ
  let v : AbovePrime S.E p := ⟨σ • l.v.val,
    by rw [← FinPlace.p_restrict _ (algebraMap ℚ S.E), eq, FinPlace.p_restrict, l.v.property]⟩
  let r := {l with v := v, τ := P.cast S.split v, norm := P.norm_cast S.split v}
  refine ⟨r, ?_, rfl, rfl, l.rotated_split split r σ rfl⟩
  have c : IsConj r.theta l.theta := FinPlace.isConj_arFrob eq
  simpa [split] using c


namespace Dusk

open ArithmeticIntersections Arith FundamentalCurve _root_.Filter

private lemma getSplit [PNT.Chebotarev] (S : FieldSetup F) (M : ℕ) :
    ∃ p : Nat.Primes, M < p.val ∧ ∃ v : AbovePrime S.E p, v.val.arFrob ℚ = 1 := by
  have big : ∀ᶠ v in degreeOne ℚ, M < v.p.val := by
    refine eventually_degreeOne_iff.mpr ?_
    filter_upwards [FinPlace.tendsto_q_cofinite.eventually (eventually_gt_atTop M)]
      with v h e using e ▸ h
  obtain ⟨v, ⟨-, w, hw, fr⟩, hm⟩ :=
    ((PNT.Chebotarev.frequently (1 : Gal(S.E/ℚ))).and_eventually big).exists
  exact ⟨v.p, hm, ⟨w, by rw [← hw, FinPlace.p_restrict]⟩, fr⟩

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

/-- Auxiliary driver at arbitrarily large split prime. -/
public theorem driver (W : Palace S) (T : Tower W.B) [Absorption T.K] [PNT.Chebotarev] (M : ℕ) :
    ∃ d : Entry W T, M < d.o.p.val ∧ d.l.theta = 1 ∧
    ∀ σ : Gal(S.E/ℚ), ∃ l : S.Scope d.o.p, l.theta = 1 ∧ l.v.val = σ • d.l.v.val ∧
      l.τ = W.P.cast S.split l.v ∧ ∀ x, l.τ (σ x) = d.l.τ x := by
  obtain ⟨N, h⟩ := S.skyline
  obtain ⟨p, big, v, fr⟩ := getSplit S (max M N)
  obtain ⟨hm, hn⟩ := max_lt_iff.mp big
  obtain ⟨e, he⟩ := W.sector_surjective p v
  obtain ⟨hs, hopen⟩ := h p hn
  obtain ⟨l, -⟩ := hopen W.toVestibule e
  let d := enter W T p e ⟨l⟩ hs
  have split : d.l.theta = 1 := by
    change (W.sector p e).val.arFrob ℚ = _
    rwa [he]
  exact ⟨d, hm, split, rotate d.l split W.P⟩

end Dusk

namespace Twilight.Style

open FieldSetup Supply

variable {s : Style S} {l : S.Scope p}

public lemma Ready.split (h : s.Ready l) (r : S.Scope q) (hr : r.theta = 1) : s.Ready r := by
  obtain ⟨m, hm⟩ := h.arranged
  have h0 := hm (fun _ => Tag.residual ..)
  have id (e : S.Emb) : r.perm e = e := by
    ext
    rw [r.perm_apply, hr]
    rfl
  exact ⟨h.ordinary, h.active, m,
    fun _ => ⟨h0.grouped, h0.blocks, h0.pos, fun e => congrArg m (id e)⟩⟩

public lemma Ready.covers (h : s.Ready l) (e : S.Emb) :
    ∃ i, s.J i ∧ (s.a.step i).factor = e := by
  classical
  obtain ⟨m, hm⟩ := h.arranged
  have h0 := hm (fun _ => Tag.residual ..)
  let t : Step S.n S.Emb := ⟨e, true, 1, Nat.zero_lt_one, by have := S.hn; omega⟩
  have pos := ((h0.blocks true).count t rfl).symm ▸ h0.pos t.factor
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp (List.count_pos_iff.mp pos)
  exact ⟨i, (Arrangement.mem_part ..).mp hi, congrArg Step.factor eq⟩

public lemma Short.up {f : Face} {x : Col → S.clock.Color} (h : s.Short p f x)
    (le : p.val ≤ q.val) : s.Short q f x := by
  have log : Digit.logP p ≤ Digit.logP q :=
    Real.log_le_log (by exact_mod_cast p.property.pos) (by exact_mod_cast le)
  have sub := Set.Icc_subset_Icc (le_refl shutter) (add_le_add_right log shutter)
  exact ⟨fun c hc => ⟨(h.clear c hc).1, fun i j k l =>
      lt_of_lt_of_le ((h.clear c hc).2 i j k l) log⟩,
    fun c hc i => sub (h.band c hc i),
    fun c hc i v j => sub (h.aux c hc i v j)⟩

end Twilight.Style
end OAI.NumberTheory.Langlands.LatticeModifications
