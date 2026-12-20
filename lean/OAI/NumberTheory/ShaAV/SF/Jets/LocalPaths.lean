module

public import OAI.NumberTheory.ShaAV.SF.Jets.Transmit
public import OAI.NumberTheory.ShaAV.MX.Bridge.Record
public import OAI.NumberTheory.ShaFiniteness.Jets.GaugePath
public import OAI.NumberTheory.ShaFiniteness.Jets.Translation

/-!
# Local paths, before twisting or assembling terms

A record of the packet evaluations on a family of paths can also record
their inverse matrices. We thereby control the transfer in both directions
over a local ring. The ramified and pair families carry special nodes and
we read off, respectively, a gauge row certificate and a translation
certificate at finite level.

With adaptations from `ShaFiniteness.Jets` (`TransferTrack`, `RamTrack`,
`GaugePath`, `Translation`); see also credits in `ShaFiniteness`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw.Table

open OAI.NumberTheory.RankCircuits EC Filter

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K} {d : ℕ} [NeZero d] (T : Table A d) {q : Nat.Primes}

def LocalPath (w : FinEmb K q) (z : A.Zone) (a : T.Path) : Prop :=
  ∀ᶠ j in atTop, ∀ k, LocalBoth w (T.forward z a j k)

/-- A family with record. -/
structure Track {I : Type} (e : ℂ ≃+* Cp q) (Y : I → Polynomial ℂ)
    (z : I → A.Zone) (a : I → T.Path) : Prop where
  need : q = A.p ∨ A.Hot q
  node : ∀ i, Y i ∈ polys (slice K e)
  site : ∀ i, T.Site (z i)
  record : ∀ᶠ j in atTop, Records K e Y (fun i => (T.packet j).eval (z i) (a i))

def spray (z : A.Zone) (a : T.Path) (j k : ℕ) :
    Matrix (CoordV u d j) (CoordV u d j) (Jet k ℂ) :=
  (Jet.psCut k).toRingHom.mapMatrix ((T.packet j).eval z a)

namespace Running
variable {T} {j : ℕ} (h : T.Running j) {z : A.Zone} (hz : T.Site z) (a : T.Path) (k : ℕ)
include h hz

lemma spray_copy : Copy (T.forward z a j k) (Jet.flat (T.spray z a j k)) :=
  h.forward_copy hz a k

lemma spray_inv :
    Copy (Ring.inverse (T.forward z a j k)) (Jet.flat (Ring.inverse (T.spray z a j k))) := by
  have hu : IsUnit (T.spray z a j k) := (h.eval_unit hz a).map _
  rw [map_inverse _ hu]
  exact (h.spray_copy hz a k).inv (h.forward_unit hz a k)

lemma spray_aug [NeZero k] :
    (Jet.augmentation k).mapMatrix (T.spray z a j k) = (T.packet j).center z := by
  ext x y
  change Jet.augmentation k (Jet.psCut k ((T.packet j).eval z a x y)) = _
  simpa using h.center _ hz a x y

end Running

namespace Track

variable {T} {I : Type} {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
    {z : I → A.Zone} {a : I → T.Path} (h : T.Track e Y z a)
include h

lemma spray : ∀ᶠ j in atTop, ∀ k x y,
    Record K e Y (fun i => T.spray (z i) (a i) j k x y) :=
  h.record

variable [Finite I]

lemma spray_inv : ∀ᶠ j in atTop, ∀ k x y,
    Record K e Y (fun i => Ring.inverse (T.spray (z i) (a i) j k) x y) := by
  filter_upwards [T.runs,h.spray] with j hj hr k x y
  rcases k.eq_zero_or_pos with rfl|hk
  · exact ⟨0,zero_mem _,fun _ => by ext i; exact Fin.elim0 i⟩
  have : NeZero k := ⟨hk.ne'⟩
  refine Record.inverse _ h.node (hr k) (fun i => ?_) x y
  rw [hj.spray_aug (h.site i)]
  exact (hj.gl _ (h.site i) q h.need e).det

lemma local_path {w : FinEmb K q} (hv : SameBall e w) (i) :
    T.LocalPath w (z i) (a i) := by
  filter_upwards [T.runs,h.spray,h.spray_inv] with j hj hr hs k
  exact ⟨(hj.spray_copy (h.site i) _ _).lokal hv
      (flat_mem (fun x y => (hr k x y).eval (h.node i))),
    (hj.spray_inv (h.site i) _ _).lokal hv
      (flat_mem (fun x y => (hs k x y).eval (h.node i)))⟩

end Track

lemma local_still {z : A.Zone} (hz : T.Site z) (w : FinEmb K A.p) :
    T.LocalPath w z T.still := by
  obtain ⟨e,he⟩ := extendFinite w
  have need : A.p = A.p ∨ A.Hot A.p := .inl rfl
  suffices h : T.Track e (fun _ : Unit => 0) (fun _ => z) (fun _ => T.still) from
    h.local_path (sameBall_of_ext he) ()
  refine ⟨need,fun _ => zero_mem _,fun _ => hz,?_⟩
  filter_upwards [T.runs] with j hj k x y
  have ha : (T.packet j).center z x y ∈ slice K e :=
    ⟨by rw [← hj.stem_copy hz x y]; exact Subtype.property _,
      (hj.gl _ hz _ need e).entry x y⟩
  simp only [hj.still _ hz,Jet.psCut_C]
  exact Record.cuts_const ha

variable {M : Type} (S : SwitchV A M) (i : u.Index) (hi : u.lvl i = d)
include hi

/-- Ramified bridge paths and a certificate preparing a gauge comparison
on a cell. The same left coefficients work across the cell. -/
theorem ram_path (hot : A.Hot q) (w : FinEmb K q) (τ : Gal(K/ℚ)) :
    ∃ a : Circle w τ → T.Path,
      ((∀ σ : Circle w τ, S.z i σ.val = S.z i τ) → ∀ σ, a σ = T.still) ∧
      (∀ σ, T.LocalPath (w.comp σ.val) (S.z i σ.val) (a σ)) ∧
      ∀ᶠ j in atTop, ∀ k r,
        ∃ C : Fin (Module.finrank ℚ K + 1) →
            Matrix (LeafV u d j k) (LeafV u d j k) K,
          ∀ σ : Circle w τ,
            let G t := separate (fun _ : CoordV u d j => Gauge.rows (A.h σ.val) k t)
            (∀ t, LocalMat (w.comp σ.val) (C t)) ∧
              (∑ t, C t * G t.val) * T.forward (S.z i σ.val) (a σ) j k = G r := by
  obtain ⟨e,he,a,hs,h⟩ := T.solid.ram S i hi q hot w τ
  have ball (σ : Circle w τ) : SameBall e (w.comp σ.val) :=
    fun x hx => (inertia_eval σ.property x (by rw [← he]; exact hx.2)).2
  have card : Nat.card (Circle w τ) ≤ Module.finrank ℚ K := by
    simpa only [IsGalois.card_aut_eq_finrank] using Nat.card_le_card_of_injective
      (fun σ : Circle w τ => σ.val) Subtype.val_injective
  replace h : T.Track e (fun σ : Circle w τ => rowVar (A.h σ.val))
      (fun σ => S.z i σ.val) a := by
    refine ⟨.inr hot,fun σ => ?_,fun σ => T.site_z S i hi σ.val,h⟩
    have unit : (World.fin e).v (A.h σ.val) = 1 :=
      A.theta_unit q ((e.toRingHom.comp K.val.toRingHom).comp (σ.val⁻¹ : Gal(K/ℚ)))
    exact mul_mem (polys.c ⟨Subtype.property _,unit.le⟩) (add_mem (one_mem _) polys.x)
  refine ⟨a,hs,fun σ => h.local_path (ball σ) σ,?_⟩
  filter_upwards [T.runs,h.spray_inv] with j hj hr k r
  obtain ⟨C,hm,hs⟩ := rowSpan (h := fun σ : Circle w τ => A.h σ.val)
    (fun σ => hj.spray_inv (h.site σ) (a σ) k) h.node (hr k)
    (Nat.le_succ_of_le card) r
  exact ⟨C,fun σ => ⟨fun t x y => ball σ _ (hm t x y),
    (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (hj.forward_unit (h.site σ) _ _)).mp
      (hs σ).symm⟩⟩

/-- Pair paths and a translation error estimate. -/
theorem pair_path {w : FinEmb K A.p} {σ : Gal(K/ℚ)} {t} (ht : S.Hit w σ t) :
    ∃ a b, T.LocalPath (w.comp σ) (S.z i σ) a ∧
      T.LocalPath (w.comp σ) (T.tor (t i)) b ∧
      ∀ᶠ j in atTop, ∀ k (x y : LeafV u d j k),
        let V := separate (fun _ : CoordV u d j => translate (A.p.val : K) k)
        ‖w (σ ((V * T.forward (S.z i σ) a j k -
            T.forward (T.tor (t i)) b j k * V) x y))‖ ≤
          ((A.p.val : ℝ)⁻¹) ^ x.2.val := by
  obtain ⟨e,he,a,b,h⟩ := T.solid.meet S i hi w σ t ht
  replace h : T.Track e (pairNode A.p) (pair (S.z i σ) (T.tor (t i))) (pair a b) := by
    refine ⟨.inl rfl,?_,?_,?_⟩
    · rintro (_|_); exact polys.x; exact add_mem polys.x (polys.c (natCast_mem ..))
    · rintro (_|_); exact T.site_z S i hi σ; exact T.site_tor _
    filter_upwards [h] with j hj
    convert hj using 1
    funext c
    cases c <;> rfl
  have hv := h.local_path (w := w.comp σ) (sameBall_of_ext he)
  refine ⟨a,b,hv false,hv true,?_⟩
  filter_upwards [T.runs,h.spray] with j hj hr k x y
  dsimp only
  rw [← he]
  exact pair_record (fun c => hj.spray_copy (h.site c) (pair a b c) k) (hr k) x y

end OAI.NumberTheory.ShaFiniteness.Jets.Raw.Table
