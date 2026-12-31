module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Through
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Bright
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Pairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris

/-!
# Dye pairs distinguish all bright inspectors
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle

open AG AG.Space

open Lamp Filter MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
  [ReelBase R] [Subsingleton R.I] [GlowAPI R]

private lemma distinguish {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I)
    {μ ι : Type} (x : μ → D.Dye Unit) (hx : ∀ j, h.Clear (x j))
    {f : D.Stone → ι}
    (cov : ∀ m ∈ R.band a, ∀ d, ∃ j, (x j).mass = m ∧
      d ∈ (x j).hit () ∧ ∀ e ∈ (x j).hit (), f e = f d)
    {K : R.Alg} [PerfectRing K R.p] (k : IsField K)
    {v : Badge S K} {z} (hz : h.Named i v z) {d e : D.Stone}
    (eq : ∀ j, (h.light i (x j)).pick v.inspector d =
      (h.light i (x j)).pick v.inspector e) :
    f d = f e := by
  have := k.nontrivial
  obtain ⟨t⟩ := (inferInstance : Nonempty (PrimeSpectrum K))
  obtain ⟨j, r, hd, g⟩ := cov _ ((hz.sector t) ▸ h.sector_band i (point z t) :
    v.sector i t ∈ R.band a) d
  have w := GlowAPI.shines h i (hx j) k v z hz
  have hd' := (w d () t).mpr ⟨r.symm, hd⟩
  rw [eq j] at hd'
  exact (g e ((w e () t).mp hd').2).symm

variable [R.Valid] [BasicMarkAPI R.p R.k R.n R.E]
  [PointMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
  [LocalMarkerAPI R.p R.k R.n R.E]

lemma lit (hO : O.Valid) (hp : D.Portrait) (p : Reading D O) (i : R.I) :
    ∃ a, ∀ᶠ q : Eon in atTop, ∀ (lo : q.Valid S a) (b t : ℕ),
      q.t ≤ t → ∀ δ : ℤ,
        ∃ (μ : Type) (_ : Finite μ) (x y : μ → D.Dye Unit),
          (∀ j, lo.Clear (x j) ∧ (y j).Clear (R.keystone t) (R.border b) ∧
            (y j).Reads 1 δ some (x j) (R.keystone q.t)) ∧
          ∀ (u : Badge S (baseAlg R.k)) d e,
            (∀ j, (lo.light i (x j)).pick u.inspector d =
              (lo.light i (x j)).pick u.inspector e) →
            p.pick u.inspector d = p.pick u.inspector e := by
  obtain ⟨B, _, v, hv⟩ := bright S i
  obtain ⟨a, ha⟩ := S.exists_poleBound v.pole
  obtain ⟨ι, _, f, hf, test⟩ := through hO p v.inspector
  refine ⟨a, ?_⟩
  filter_upwards [pairs hp hf.isClopen_fiber a] with q h lo b t hq δ
  obtain ⟨μ, _, x, y, hw, cov⟩ := h b t hq δ
  obtain ⟨z, hz⟩ := (lo.named_exists_iff i v).mpr (ha i)
  refine ⟨μ, inferInstance, x, y, hw, ?_⟩
  intro u d e eq
  obtain ⟨K, _, _, _, g, j, same⟩ := hv u
  obtain ⟨d, rfl⟩ := (MulAction.surjective (op j)) d
  obtain ⟨e, rfl⟩ := (MulAction.surjective (op j)) e
  have same' : v.inspector.map g = (j • u.inspector).map (fromBase _) := by
    rw [← u.smul_inspector, Badge.map_inspector, Badge.map_inspector, same]
  rw [← p.shift, ← p.shift]
  refine test g same' (distinguish lo i x (fun a => (hw a).1) cov
    (Field.toIsField K) (hz.map g) ?_)
  intro a
  rw [← Badge.map_inspector, same', ← Scan.map, ← Scan.map, Scan.shift, Scan.shift, eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle
