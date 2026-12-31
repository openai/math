module

public import OAI.NumberTheory.Langlands.LatticeModifications.Decorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Pennant
import OAI.NumberTheory.Langlands.LatticeModifications.EagleBadge
import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Purser
import OAI.NumberTheory.Langlands.LatticeModifications.Swatch.Muster
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Tray
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Post.PostProof

/-!
# Holding the ceremony

At high stages, uniform receipts and affordable runs from the
purser lead to a balanced posting. Combined with the pennant,
this gives the dress theorem.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open Peak Wall Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Filter Swatch Subunion

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  {σ : Summit t Ω}
  {F G J : Face} {f : Feather s F} {C : Crate t G} {D : Crate t J}
  {m : Brocade t.air.shape} {c : m.Seal σ.A.D} {n : ℕ+}
  {a : Regalia t.air.shape.Panel}

section Posting

variable {ux : t.air.shape.Panel → G → ℝ} {uy : t.air.shape.Panel → J → ℝ}
variable {p : Invoice C.Q.dir} {q : Invoice D.Q.dir}
variable {U : p.I → Set σ.A.D.Stone} {V : q.I → Set σ.A.D.Stone}
variable {j : ℕ} {r δ : ℝ}

lemma holds {k : D.Q.Coffer n} {x} (h : k.Badge a uy x) :
    (k.post a uy).Holds x := by
  have win := h.win
  have other := h.other
  rw [Counter.npoly_zero] at win other
  exact ⟨other,win⟩

lemma posted {b : Bool} (hq : σ.Uniform f c n a b D uy q V)
    {A : Swatch σ.A.D.Stone} (cl : ∀ i ∈ q.s, V i ∈ A.coins)
    (eq : ∀ j, f.cover J (uy j) = f.cover G (ux j))
    {d i} {run : Set A.Color → (σ.mount f d i).Q.Coffer n}
    (rd : Receipts run c b D)
    {v : σ.Deck b D.Y i} (hv : (σ.mount f d i).IsRamp (σ.ramp f d D v)) :
    let tray := Counter.tray a (fun j => (σ.mount f d i).inlet G (ux j)) run
    tray.Posted (entry q V A tray) (rampDesk hv) := by
  dsimp only
  refine ⟨hq.eligible,fun _ _ => A.mark_sub _,?_⟩
  intro i hi
  obtain ⟨k,h,pr⟩ := hq.badge i hi
  apply (holds h).forward
  exact Counter.Coffer.link _ _ _ _ (rd v hv _ (cl i hi) k pr) (fun j => rampDesk_hor hv (eq j))

variable (hp : σ.Uniform f c n a false C ux p U)
  (hq : σ.Uniform f c n a true D uy q V)
  (dis : ∀ d, ‖charge p U (σ.A.D.etch d) - charge q V (σ.A.D.etch d)‖ ≤ δ)
  (hom : a.Homog j)
  (pos : 0 < r)
  {hx : G → ℚ}
  (bounds : ∀ j i, |r * ux j i| ≤ hx i)
  {d : F → ℚ} {hy : J → ℚ} {Cst : ℚ}
include hp hq dis hom pos bounds

private lemma accounts
    {A : Swatch σ.A.D.Stone} (ms : Musters p U q V A)
    (cl : ∀ W ∈ A.coins, IsClopen W)
    {i} {u : σ.Deck false C.Y i} {v : σ.Deck true D.Y i}
    {run : Set A.Color → (σ.mount f d i).Q.Coffer n}
    (paid : PaidRun run (qr hx) r)
    (rc : Receipts run c false C) (rd : Receipts run c true D)
    (g : (σ.saddle f d C D u v).Good hx hy Cst) :
    Peak.Balanced g p q (a.budget j r) δ := by
  let tray := Counter.tray a (fun j => (σ.mount f d i).inlet G (ux j)) run
  let := σ.A.D.action
  exact ms.balanced g hom tray
    ⟨Counter.tray_valid _ _ _ paid.split, pos, paid.nn,
      fun j => inlet_fits g.mount.healthy (bounds j), fun s _ => paid.paid s⟩
    (posted hp ms.left (fun _ => rfl) rc g.left)
    (posted hq ms.right (hq.matches hp) rd g.right)
    cl σ.A.D.plaques.denseRange_diagram dis

private lemma eventually_balanced
    (armed : σ.A.Armed) (trade : m.Trade σ.A c n) (hx0 : 0 ≤ qr hx)
    (backs : t.air.shape.Backs m.aperture (t.air.arrange (f.cover G (qr hx))) r)
    (d : F → ℚ) :
    ∀ᶠ i in σ.F.bunker.skyfilter, ∀ {u v} (g : (σ.saddle (i:=i) f d C D u v).Good hx hy Cst),
      Peak.Balanced g p q (a.budget j r) δ := by
  have ms := musters p U q V
  have coins W (h : W ∈ (muster p U q V).coins) : σ.A.D.Coin W := by
    rcases (ms _).mp h with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact hp.coin trade i hi
    · exact hq.coin trade i hi
  filter_upwards [purser armed trade coins C D hx0 backs d] with i h u v g
  obtain ⟨_,paid,rc,rd⟩ := h g.mount.healthy
  exact accounts hp hq dis hom pos bounds ms (fun _ h => (coins _ h).clopen) paid rc rd g

end Posting

public theorem Sound.decorum (h : σ.Sound)
    (sound : Counter.Battalion.SoundDzeroAPI.{1})
    (armed : σ.A.Armed) (epoch : Nonempty σ.A.Epoch)
    (P : ∀ i, (σ.X i).Pennant) :
    σ.Decorum := by
  refine ⟨epoch, ?_, ?_⟩
  · intro G J hx C D B δ d0 hc hd F f hy c μ fit fc fd
    filter_upwards [h.monic sound P fit] with i mon u v
    exact ⟨h.saddle_good fit hc hd fc fd u v, fit.μ_pos, mon, d0, Or.inl ⟨rfl,rfl⟩⟩
  · intro G J m c c' n j a px py ux uy φx φy X Y p q hx r δ
      trade port hom hp hq clear d0 dis hc hd F f hy cst μ fit fc fd
    obtain ⟨U,x,ex⟩ := uniform hp (port false) fc
    obtain ⟨V,y,ey⟩ := uniform hq (port true) fd
    have e d : ‖charge p U (σ.A.D.etch d) - charge q V (σ.A.D.etch d)‖ ≤ δ := by
      rw [charge,charge,ex,ey]
      exact dis d
    have hx0 : 0 ≤ qr hx := by
      intro i
      change 0 ≤ (hx i : ℝ)
      exact_mod_cast (fit.pos_x i).le
    filter_upwards [h.monic sound P fit,
      eventually_balanced x y e hom clear.pos clear.bounds (hy:=hy) (Cst:=cst) armed trade hx0
        (by rw [width fc]; exact clear.backs) (Feather.overhead F hx hy cst)]
      with i mon bal u v
    exact ⟨h.saddle_good fit hc hd fc fd u v, fit.μ_pos, mon, d0, bal _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
