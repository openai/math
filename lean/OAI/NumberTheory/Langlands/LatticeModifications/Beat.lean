module

public import OAI.NumberTheory.Langlands.LatticeModifications.MintRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Copper
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Discretion

/-!
# Sales beats and album assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG

lemma price_deskMask {R : Roster} (T : Shape R) (i : R.I)
    {k} (d : (T.profile i).Desk k) :
    T.widthPrice (T.deskMask i d) = T.deskClass i d := by
  classical
  let L := T.widthPrice.comp T.signed
  have hf (x : T.Panel) : L (Pi.single x 1) = EPicR.cls (T.panelLine x) := by
    simp [L,widthPrice_signed_formula, Pi.single_apply]
  rw [deskMask, ← LinearMap.comp_apply, Profile.map_sticker _ _ _ (Nat.Prime.one_lt Fact.out)]
  unfold deskClass
  congr 1
  funext j
  exact hf _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open Wall AG FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {T : Shape (l.roster Unit)} {O : Layer T} {X : Farm O}
  {a : S.QuakeShape} {s : Bool} {h : Neutral l.perm (a.profile s).word}
  {k : Option S.clock.Aux} {D b ℓ : ℕ}

lemma Deal.sale (h : Neutral l.perm (a.profile s).word) (deal : Deal l D b ℓ) :
    Sale (l.roster Unit) D b ℓ (D * (1 + (a.one s h).thickness () + 1)) := by
  have len : (a.profile s).word.length = Fintype.card S.Leg :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr (a.arr s).legEquiv)
  have : 1 + (a.one s h).thickness () + 1 = sleeve S := by
    change 1 + (3 * (a.profile s).word.length + 2) + 1 = _
    unfold sleeve
    omega
  rw [this]
  exact ⟨deal.pos, deal.perm, deal.breadth, deal.pow, deal.level⟩

structure Beat (X : Farm O) (b : ℕ) (k : Option S.clock.Aux)
    extends Spool.Thread X (S.Call b k) where
  tuned (x : X.special.space.Pt) :
    (vein.sig x).High ∧ (vein.sig x).index = 0 ∧
      ((vein.sig x).score [] (Hasse.Sig.mid b) = 0 → (vein.sig x).Terminal)

abbrev Beat.horiz (t : Beat X b k) := t.vein.horiz

structure Claim (z : X.param.Touch) (t : Beat X b k) where
  test : S.Call b k → ℝ → ℝ → Prop
  offers : t.toThread.offers z test

variable {M : Marks a}

set_option backward.isDefEq.respectTransparency.types false in
lemma chorus [ChartedAPI (l.roster Unit).k] (law : VeinMixLaw)
    (walk : Walkup X) (t : ∀ m : M.Atom, Beat X b m.1) :
    ∃ u : Album X M b, u.Valid ∧ (∀ sig ∈ u.songs, Tuneful (M := M) sig) ∧
      u.horiz = (fun m => (t m).horiz) ∧
      ∀ {r} (hr : 0 < r) (x : X.space l.field.ring) hx hz,
        let z : X.param.Touch := ⟨l.field.valEnv hr,x,hx,hz⟩
        ∀ p : ∀ m, Claim z (t m), u.asks z (fun y f d => ∀ m, (p m).test (y m) (f m) d) := by
  obtain ⟨u,hu,hh,hs,ha⟩ := Spool.thread law walk.chart walk.sp walk.arr (fun m => (t m).toThread)
  refine ⟨u,hu,?_,hh,?_⟩
  · rw [hs]
    rintro _ ⟨x,rfl⟩ m
    exact (t m).tuned x
  · intro _ _ _ _ _ z p
    exact ha z (IsAlgClosed.of_ringEquiv l.field.K z.A.K (RingEquiv.refl _)) _ (fun m => (p m).offers)

lemma ordinary [TagAPI (l.roster Unit)] (deal : Deal l D b ℓ)
    (n : Darning X (a.one s h) ℓ)
    {H} (valid : n.Valid H) (d : (a.profile s).Desk k) :
    ∃ t : Beat X b k, t.horiz = H ((a.one s h).deskMask () d) ∧
      ∀ {r} (hr : 0 < r) (x : X.space l.field.ring)
        {C : Scene (a.one s h) l.field} (y : C.Framed), n.Through x y.pilot.data →
        ∀ hx hz,
        t.toThread.offers ⟨l.field.valEnv hr,x,hx,hz⟩
          (fun σ f u => ∀ v ∈ Set.Icc 0 (r*u), ReadyTags C v →
            S.Receipt D v ((y ()).bank d) σ (r*f)) := by
  have sale : Sale (l.roster Unit) D b ℓ (D * (a.one s h).thickness ()) :=
    (deal.sale h).mono (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨v,hv⟩ := TagAPI.tag (a.one s h) (a := k) () sale d (S.rack k).numbered
  obtain ⟨t,ht,hs,hw⟩ := valid.sell hv deal.perm _ ((a.one s h).price_deskMask () d)
  refine ⟨⟨t,fun x => ?_⟩,ht,fun hr x _ y => hw _ y hr x⟩
  obtain ⟨z,hz⟩ := hs (Set.mem_range_self (f := t.vein.sig) x)
  rw [← hz]
  exact hv.viable z

lemma mintRaw (l : S.Scope p) [ChartedAPI (l.roster Unit).k]
    [TagAPI (l.roster Unit)] (law : VeinMixLaw) :
    MintRaw l where
  single := by
    intro a T O X D b ℓ walk ss deal h n H valid M
    choose t ht offer using fun (s : M.Side) k (w : a.Horizon s k) =>
      ordinary deal (n s) (valid s) ((a.profile s).seat w)
    let t' : ∀ m : M.Atom, Beat X b m.1 := fun m => Marks.casesAtom _ m t (by rintro ⟨⟩)
    obtain ⟨u,hu,hs,hh,ha⟩ := chorus law walk t'
    refine ⟨u,hu,hs,fun s k w => ?_,?_⟩
    · rw [hh]
      exact ht s k w
    · intro r hr x C y hy hx hz
      let c : ∀ m, Claim ⟨l.field.valEnv hr,x,hx,hz⟩ (t' m) :=
        fun m => Marks.casesAtom _ m (fun s k w =>
          ⟨_,offer s k w hr x (y s) (hy s) hx hz⟩) (by rintro ⟨⟩)
      refine hu.mono (ha hr x hx hz c) ?_
      intro _ _ _ _ _ hc s v hv htv k w
      exact hc (M.usual s k w) v hv htv

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet
