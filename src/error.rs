//! Typed error surface for library consumers.
use std::fmt;

/// Broad category of a Problema error so callers can handle failures
/// programmatically without string matching.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorKind {
    /// Malformed JSON, invalid schema, unknown operator, or out-of-range input.
    Input,
    /// Question requires a domain pack or feature that is not enabled/registered,
    /// or falls outside the supported fragment.
    Unsupported,
    /// Lean elaboration, kernel check, Nanoda replay, or provenance check failed.
    Verification,
    /// Required external toolchain (`lean`, `lake`, `leanexport`, `nanoda_bin`)
    /// is missing, wrong version, or failed to start.
    Toolchain,
    /// Filesystem or standard-input I/O failure.
    Io,
    /// Any other internal or solver error.
    Other,
}

/// Error returned by Problema's public API.
#[derive(Debug)]
pub struct Error {
    kind: ErrorKind,
    inner: anyhow::Error,
}

impl Error {
    /// Classify an error into its [`ErrorKind`].
    pub fn kind(&self) -> ErrorKind {
        self.kind
    }

    /// The underlying error chain as an [`anyhow::Error`].
    pub fn as_anyhow(&self) -> &anyhow::Error {
        &self.inner
    }

    pub(crate) fn classify(err: anyhow::Error) -> Self {
        if err.downcast_ref::<std::io::Error>().is_some() {
            return Self {
                kind: ErrorKind::Io,
                inner: err,
            };
        }
        let msg = format!("{err:#}");
        let kind = if msg.contains("Install elan")
            || msg.contains("cannot start `lean`")
            || msg.contains("cannot start `lake`")
            || msg.contains("nanoda_bin")
            || msg.contains("leanexport")
            || msg.contains("`lake build` failed")
            || msg.contains("cannot use the Lean library")
        {
            ErrorKind::Toolchain
        } else if msg.contains("Submission.lean:")
            || msg.contains("provenance")
            || msg.contains("nanoda")
            || msg.contains("axiom")
            || msg.contains("refused")
            || msg.contains("fidelity wording changes")
            || msg.contains("certificate bound to a different problem")
            || msg.contains("duplicate row")
            || msg.contains("duplicate value in set")
            || msg.contains("coverage required")
        {
            ErrorKind::Verification
        } else if msg.contains("there is no family")
            || msg.contains("this form is too narrow")
            || msg.contains("no translation")
            || msg.contains("not enabled")
        {
            ErrorKind::Unsupported
        } else if msg.contains("expected ")
            || msg.contains("duplicate JSON key")
            || msg.contains("reserved key")
            || msg.contains("write 0 instead of -0")
            || msg.contains("input exceeds")
            || msg.contains("input too deep")
            || msg.contains("unknown ")
            || msg.contains("invalid ")
            || msg.contains("missing ")
        {
            ErrorKind::Input
        } else {
            ErrorKind::Other
        };
        Self { kind, inner: err }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:#}", self.inner)
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.inner.source()
    }
}

impl From<anyhow::Error> for Error {
    fn from(err: anyhow::Error) -> Self {
        Self::classify(err)
    }
}

impl From<std::io::Error> for Error {
    fn from(err: std::io::Error) -> Self {
        Self {
            kind: ErrorKind::Io,
            inner: err.into(),
        }
    }
}

impl From<serde_json::Error> for Error {
    fn from(err: serde_json::Error) -> Self {
        Self {
            kind: ErrorKind::Input,
            inner: err.into(),
        }
    }
}
