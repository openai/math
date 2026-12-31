module

public import OAI.NumberTheory.Langlands.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Optics

/-!
# Making the summit's sites

For any pair and any season, choose the site. Use a fallback (on
the diagonal in a fixed season) when we don't have input guarantees.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open Wall

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  {hΩ : Ω.Nonempty} (valid : t.Valid)
  {F : (t.joint hΩ).Fort t.fan}
  (solid : F.Solid)

variable [Vent] [r : Roofs] [v : VentLaw]
include valid solid r v

private lemma local_site {n} (hn : t.fan.P ≤ n)
    {x y} (h : (t.air.season n).Fits x y) (d) :
    ∃ a, ∀ i α, F.bunker.fee i α a =
      (F.X i).dome.read (t.air.season n) d x y α := by
  refine ⟨⟨fun i => (F.X i).dome.read (t.air.season n) d x y, ?_, ?_⟩, fun i α => rfl⟩
  · intro i
    obtain ⟨q,hq⟩ := (F.X i).touch (valid.season hn) d h
    have e : (t.air.season n).L = F.bunker.depth i := valid.active.depth
    rw [hq,e]
    exact q.gauge (solid.policy.day i).good.toRegular (solid.policy.positive i).le
  · rintro i j _ ⟨u,rfl⟩
    exact u.read (valid.season hn) d h

variable [HaveLocale]

private lemma site_at (n : ℕ) (x : s.Pair) :
    ∃ a, t.fan.P ≤ n → t.air.holds n Ω x →
      ∀ {d : l.Imprint Ω}, s.Marks d x →
        ∀ i α, F.bunker.fee i α a =
          (F.X i).dome.survey (t.air.season n) ((l.imprint hΩ).etch d) (t.air.pair x) α := by
  by_cases p : t.fan.P ≤ n ∧ t.air.holds n Ω x
  · obtain ⟨d,m⟩ := Spire.Gateway.exists_marks p.2.1
    obtain ⟨a,ha⟩ := local_site valid solid p.1 p.2.2 ((l.imprint hΩ).etch d)
    refine ⟨a, fun _ _ _ m' => ?_⟩
    rw [m'.unique m]
    exact ha
  let d : l.Imprint Ω := ⟨fun _ => x.1.label,fun _ => hΩ.some,hΩ.some_mem⟩
  obtain ⟨a,_⟩ := local_site valid solid le_rfl (Fan.Link.refl (t.air.single x.1))
    ((l.imprint hΩ).etch d)
  exact ⟨a, fun hn h => (p ⟨hn,h⟩).elim⟩

lemma aerie (ν₀ L) :
    ∃ view leg site, (mk hΩ F solid ν₀ L view leg site : Summit t Ω).Reads := by
  choose view leg using l.exists_view hΩ
  choose site hs using site_at valid solid
  exact ⟨view,leg,site,fun hn _ h => hs _ _ hn h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
