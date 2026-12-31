module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.RunProof
public import OAI.NumberTheory.Langlands.AG.Cup.Degree.Valid.Descriptor
import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild

/-! # Localizing vertical charges -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel

open Langlands
open Wall Langlands.AG Space Cup GD Basket

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
variable {m : ℤ} {f : M.space ⟶ O.space} {s : Stroke M.gd}

section Slice

open Shape

private lemma raw_equiv {Y : Space R.k} {q : Y ⟶ S.inputs} {n l : ℕ∞}
    {P : Reframe n q} {u : Y ⟶ S.atlas l}
    (hu : P.Equivariant (S.atlasAct l) u) :
    ∃ Q : Reframe.Raw S n Y, Q.Equivariant (S.atlasAct l) u := by
  obtain rfl : S.zeroInput Y = q := hom_ext fun _ y => hu.inputs y
  exact ⟨P, hu⟩

variable [NeZero O.level] [ChartDimAPI R.k] [WingIsolation R] [RoomLaw R]

lemma Basket.prize (a : Yard O) (hf : LiesOver M f m)
    {d : ℕ} (hd : m = S.overhead O.level + d) : Prize M d := by
  intro Z hz g z U op hz' alone
  obtain ⟨T, ot, t, r⟩ :=
    RoomLaw.earn a.atlas.charted hz _ (transverse_of_orbit op hz' alone)
  refine ⟨_, ot, t, ?_⟩
  intro v hv w e
  have y := (a.stage hf).charted
  have p := pb.isPullback M.special.base g
  obtain ⟨x, rfl, rfl⟩ := p.exists_pt _ _ e
  obtain ⟨Q, hQ⟩ := raw_equiv M.special.equivariant_base
  obtain ⟨_, _, hx⟩ := r y Q hQ p x hv
  have wx := (y.pullback hz a.atlas.charted p).dimCl_map_le y (pb.fst ..) x
  have bound := (WithBot.coe_le_coe.mpr hx).trans ((dimCl_le_dim _).trans hf.dim)
  rw [hd, overhead_eq, add_comm (_:ℤ), ← Nat.cast_add] at bound
  have b : dimCl x ≤ (d : ℕ∞) := by
    refine (ENat.add_le_add_iff_right
      (ENat.natCast_ne_top (Fintype.card (S.Wing O.level)))).mp ?_
    rw [← Nat.cast_add]
    exact WithBot.coe_le_coe.mp bound
  exact WithBot.coe_le_coe.mpr (wx.trans b)

variable [MeadowQP R.toGround] {I : Type} {b : I → Badge S (baseAlg R.k)}

/-- Isolating the canopy cut near a root. -/
lemma canopy_narrow {l : ℕ} [NeZero l] (hb : Orchard b l) (i : I) :
    let x := (b i).low l
    ∃ T, IsOpen T ∧ ratPt x ∈ T ∧ ∀ v ∈ T, v ∈ (b i).canopy l →
      ptMap (wing x) v = ptMap (wing x) (ratPt x) → v = ratPt x := by
  intro x
  have c : Charted (S.atlas l) := flightPQP.charted
  refine wing_narrow c (Reframe.equivariant_id (P := S.atlasAct _)) x _
    ((ptMap_id _).trans (here_bpt x).symm)
    (closed_canopy ..) (stable_hull _ _) ?_
  intro v hv
  obtain ⟨v, rfl⟩ := (range_red _).ge hv
  apply ((c.red (closed_canopy ..).isLocallyClosed).dimCl_map_le c _ v).trans
  have h := hb.dim i
  rw [overhead_eq] at h
  exact WithBot.coe_le_coe.mp ((dimCl_le_dim v).trans h)

lemma Basket.garden [Finite I] (a : Yard O) (hf : LiesOver M f m)
    {d : ℕ} (hd : m = S.overhead O.level + d)
    (hb : Orchard b O.level) (i : I) {c : Comb ((b i).low O.level)}
    (hc : c.Sound ((b i).twigs O.level)) :
    ∃ T, Quiet c (brush O b) T ∧ Reach M c T d := by
  obtain ⟨T, op, t, alone⟩ := canopy_narrow hb i
  obtain ⟨U, q⟩ := findQuiet a hb i rfl hc op t alone
  exact prize_claim a hc (Set.mem_iUnion.mpr ⟨i, root_mem i⟩) q (prize a hf hd)

end Slice

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

lemma Basket.coin [NeZero O.level] [ChartChowAPI R.k] [MeadowQP R.toGround]
    [Good (pt R.k)] [AngleLaw R] [ChowPointAPI R.k] :
    Shelf.Coin O where
  qp := MeadowQP.pqp _
  dual := by
    intro
    let := AngleLaw.meadow (R := R)
    exact ⟨_, (pt_duality R.k).strong (MeadowLaw.meadow _)⟩
  click := by
    intro
    rw [← Op.thenAs_eval _ _ (Subsingleton.elim _ (𝟙 _)) Notch.repEarth,
      Notch.split, Op.unit_eval]

variable [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [FlatAPI R.k]
  [CarrierAPI R.k] [EulerAPI R.k] [ChernAPI R.k] [Cup.API R.k]

lemma Basket.collect {H : Shelf M} (h : H.Stock f s m)
    {μ : Cup.Degree O.spAct.gd (S.overhead O.level)} (v : μ.Valid)
    {ls : List M.special.gd.lineR} (hl : ∀ x ∈ ls, x ∈ port _)
    (hm : m = S.overhead O.level + ls.length)
    {n} (hn : n = m+1) (θ : ECy M.space n) :
    bounty μ M m θ s ls = H.dues μ s m θ ls := by
  rw [bounty, ← Shelf.gather_push h hn θ,
    v.laws.push h.special h.lies.dim h.stage.charted h.dim h.stage.proper H.mapGD h.cart hl]
  exact v.formula h.thin (h.stage.comp h.special) h.dim _ h.sheet.w.symm
    (port_list_pull H.mapGD hl) (by rwa [List.length_map]) _

theorem harvest (S : Shape R)
    [WingIsolation R] [RoomLaw R] [MeadowQP R.toGround]
    [Good (pt R.k)] [AngleLaw R] [ChowPointAPI R.k] :
    HarvestAPI S where
  receipts := by
    intro O _ D r ν μ hr M f m hf I _ b s hs c hc hc' ls hl hm n hn θ
    have a : Yard O := ⟨hf.layer, hr.valid.charted, hr.valid.fresh.toAiry, Shape.flightPQP,
      lineQP, MeadowQP.pqp⟩
    obtain ⟨H, h, e⟩ := exists_stock a hf hs
    obtain ⟨g, sum, inv, read⟩ := Shelf.readout hr h coin hs.orchard e hn θ ls hm
    refine ⟨g, (collect h hr.valid hl hm hn θ).trans sum, inv, ?_⟩
    intro i d
    obtain ⟨T, q, z⟩ := garden a hf hm hs.orchard i (hc i)
    have hy : O.spBase.app (r.lands (b i) d) = (b i).low O.level := by
      let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
      exact r.base _ _
    obtain ⟨p, B, t, hp, hb, ht, h1, h2, u, v, w⟩ := desk a h e hy
      (Set.mem_iUnion.mpr ⟨i, root_mem i⟩) (hc i) (hc' i).op q z
    have := u.good
    have := v.good
    have := w.good
    exact ⟨p, B, hp, h1, h2, hb, u.good, v.good, w.good, read i d hp ht hb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
